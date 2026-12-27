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
private def s38995 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 1044949472826425366) (lf 90117)) (node (lf 8265006124671624773776) (lf 1117012563684425818) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 918828889097732140) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 936830095480487944) (lf 15504007331) (lf 15504007331))) (node (node (lf 109960357789828) (lf 3228009) (lf 828759099465662500) (lf 109960357789828)) (node (lf 96218878664867) (lf 12885426228) (lf 96218878664867) (lf 96218878664867)) (node (lf 927853687049044106) (lf 123152416636980) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893035) (lf 7305766411889671651336) (lf 893035) (lf 893035))) (node (node (lf 10805715081) (lf 13422911560) (lf 8560262124484747264048) (lf 10805715081)) (node (lf 4362477609) (lf 85765396955164) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 1008911876761583680) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 8560054939110678544396) (lf 2040055) (lf 2040055))) (node (node (lf 1279039888305635340) (lf 112155286732811) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466222563498) (lf 1008911876090232872) (lf 104466222563498) (lf 104466222563498)) (node (lf 999920078253867162) (lf 9150593986731289870426) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 7305703368091958116372) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3162439) (lf 114361558581274) (lf 1138823)) (node (lf 15235080355) (lf 126453166358630) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 1008900882987483180) (lf 56629748359235) (lf 56629748359235)) (node (lf 108203214782563847118798886) (lf 8559964864919107715080) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 8781695104366632828964) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 12214681654) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832771277) (lf 900819989488533558) (lf 14832771277) (lf 14832771277)) (node (lf 61030076833839) (lf 5682263784414951669772) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 868363) (lf 122059750834270) (lf 12013723795)) (node (lf 12282388627) (lf 8043600157037493141532) (lf 12282388627) (lf 12282388627)) (node (lf 14564352199) (lf 8486484168583169130568) (lf 14564352199) (lf 14564352199)) (node (lf 141303956054201) (lf 936859782563315724) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6936696433977169445004) (lf 1035927979182309430) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216672815) (lf 116555346772008) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 1117019159881777254) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 8560199058696801173524) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 8560036935707285307424) (lf 2483134469)) (node (lf 56628540153895) (lf 112160655638556) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 918839882200645684) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 7305649318299359805448) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 3416479) (lf 936857585284857894) (lf 647185)) (node (lf 8707709976289488437388) (lf 126457259802696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 981884781439172662) (lf 14027448519) (lf 14027448519)) (node (lf 202317388120112) (lf 6124994649384040972300) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 954848892909928580) (lf 85770362912779) (lf 8191327255104513048646) (lf 954848892909928580)) (node (lf 105015777091763) (lf 1035913683316555804) (lf 105015777091763) (lf 105015777091763)) (node (lf 1108004269683425430) (lf 9150539935839179931724) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1810621) (lf 6125012668180596998164) (lf 1810621) (lf 1810621))) (node (node (lf 6375858207) (lf 105562176995392) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 819749693805723692) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818520) (lf 114361021407280) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178785) (lf 6125039690877872898070) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3277151) (lf 972891879459455008) (lf 581639)) (node (lf 26940786663433) (lf 15033172008) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270217) (lf 1035940071326974004) (lf 14564270217) (lf 14564270217)) (node (lf 7047028777) (lf 828755799051681800) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433759) (lf 10470088732) (lf 1071957877793341482) (lf 1433759)) (node (lf 11745452199) (lf 14228111444) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 8265060184905422045248) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023603) (lf 6272613637970259607564) (lf 2023603) (lf 2023603))) (node (node (lf 10404098780955983101962) (lf 136348502523944) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 109955995041832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 8486484175180238897236) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 8560009907512451268628) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777233) (lf 112159515197516) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197695649) (lf 8043645201829859950636) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345375905) (lf 6272523563778688778248) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 7305703369191469744150) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 6125039693076896153626) (lf 155659)) (node (lf 2617548835) (lf 123154362876000) (lf 2617548835) (lf 2617548835)) (node (lf 1679555) (lf 8265096202707324796972) (lf 1679555) (lf 1679555)) (node (lf 1941737) (lf 8781316786604770230280) (lf 1941737) (lf 1941737))) (node (node (lf 221195) (lf 3457387) (lf 936845490522554404) (lf 221195)) (node (lf 783720904639398026) (lf 14630469684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 1117019159478976564) (lf 1679437) (lf 1679437)) (node (lf 892973) (lf 936857583271591944) (lf 892973) (lf 892973))) (node (node (lf 14027071633) (lf 14228185172) (lf 114361961480254) (lf 14027071633)) (node (lf 106114751783085) (lf 981870486713860124) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1035933475868033088) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 8560081960708442816524) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397517) (lf 9060565044) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465551409306) (lf 954873077803057192) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305051) (lf 1035947769519194202) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 8560081965106489327636) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3293511) (lf 936859783502839834) (lf 1204363)) (node (lf 1351717) (lf 9060728938) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 94566456573996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805726957799) (lf 7453178234893030866952) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479126669) (lf 3252619) (lf 936845490656772134) (lf 112710479126669)) (node (lf 130303739125901) (lf 112163071557696) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 8486421108292781178934) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040902830) (lf 6272559594774731063308) (lf 16040902830) (lf 16040902830))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 1071975470918910040) (lf 7748434236364146507923)) (node (lf 1387172460461703188) (lf 8043645193033766928412) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16577667271) (lf 1008916274808094792) (lf 16577667271) (lf 16577667271)) (node (lf 1153058410315055288) (lf 972891878117277708) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8117414155484147122316) (lf 1116992771199516683) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719070564040734) (lf 1035947767908483112) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364451359) (lf 114358337101832) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326231) (lf 1071971070456479764) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 7969786161343779700768) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 126454307012636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477237858288345096) (lf 105560230330420) (lf 1477237858288345096) (lf 1477237858288345096)) (node (lf 9076843046387410583718) (lf 8560027915313891016712) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044590002182) (lf 3539325) (lf 972891879862108198) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 116561923440716) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1008906379203444790) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 7453160222693544607756) (lf 1007735) (lf 1007735))) (node (node (lf 116558702747780) (lf 100059182333959) (lf 999917878491463768) (lf 116558702747780)) (node (lf 105015777091735) (lf 94561490010152) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 9150566957436944203852) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529118) (lf 936833394820726804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966595743) (lf 1035937874786959432) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 981879282806980652) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212113) (lf 13960151157) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195173) (lf 7305631311597431685142) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3408225) (lf 8560289137286418513952) (lf 1630343)) (node (lf 57727649128485) (lf 1032232) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 981901273039798324) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 7453277314084833198088) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 327691) (lf 114361558761520) (lf 1187857)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 8043735284817523802176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 135255098540210) (lf 6493992581253686394892) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10537361555) (lf 8456044555) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184567) (lf 123151745187880) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 8486511196778003169364) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 936838892378947604) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652048) (lf 1117009264881107028) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602264933595480224) (lf 864785694911365164) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005126304) (lf 936825697433911304) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440941) (lf 972878684648833046) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 6493992588950267789338) (lf 548883)) (node (lf 3422871587) (lf 1117015860944044043) (lf 3422871587) (lf 3422871587)) (node (lf 1745097) (lf 8265123224305089069100) (lf 1745097) (lf 1745097)) (node (lf 1892455) (lf 6124994647185017716744) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3375473) (lf 114361558663204) (lf 1269899)) (node (lf 24741897609229) (lf 16643981364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495254455082893324) (lf 136347898544180) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 15906480301) (lf 8781541966586139164680) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 14630469643) (lf 972886383511928902) (lf 1543675923)) (node (lf 97318457409680) (lf 1116978477548240924) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531287650886656020) (lf 918844282260521032) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 1693419988264583256) (lf 1044936278015803404) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506572230805) (lf 136348770959412) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559213) (lf 954875276826345512) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1035951066711900256) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 1071957876316946452) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3457353) (lf 6493992592248802672672) (lf 1597587)) (node (lf 10773096719422698307588) (lf 136347898544139) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893181639) (lf 954863182198259764) (lf 13893181639) (lf 13893181639)) (node (lf 135805324288167) (lf 828750301493461000) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552966797) (lf 3449251) (lf 891813892429758502) (lf 112711552966797)) (node (lf 103915728511117) (lf 126456722931776) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 8043735279319965663286) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 7305577262904345001996) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29139004465157) (lf 774704907143184412) (lf 8560181067388035842110) (lf 29139004465157)) (node (lf 34638307680295) (lf 8486421093999130017820) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005335) (lf 1035937873914544200) (lf 14967005335) (lf 14967005335)) (node (lf 1007707) (lf 6051207677487115059220) (lf 1007707) (lf 1007707))) (node (node (lf 2214846487) (lf 900825487650652224) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 1035951066443415592) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321435) (lf 792714906532446228) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 8560289130689348747284) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3277145) (lf 999900283084193824) (lf 1155205)) (node (lf 819750800901554310) (lf 11543085096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 981894675969933364) (lf 13490512009) (lf 13490512009)) (node (lf 8121032807) (lf 828753600028393480) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433745) (lf 3441023) (lf 8560262118987189125158) (lf 1433745)) (node (lf 7449468971) (lf 13691076684) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1035927978309894198) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 6051225687487578062860) (lf 1007699) (lf 1007699))) (node (node (lf 1252030384766599174) (lf 109960223064104) (lf 1071978771064406110) (lf 1252030384766599174)) (node (lf 105015642841255) (lf 954857684640038952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549291054346960968) (lf 1008918475173527628) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17249018081) (lf 6051252713483388846100) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095703) (lf 981896874993221643) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 94566456131628) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490641) (lf 118761215451224) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 7305649325995941199894) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 936839992964333604) (lf 9740061023700435124228)) (node (lf 10920940892388331913224) (lf 116559775957036) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 58829979623499) (lf 1117009263874179124) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 8781442887394336833544) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 2214731785) (lf 11543863340) (lf 7305766433879904206896) (lf 2214731785)) (node (lf 35737416622121) (lf 136354475212896) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 94567060553772) (lf 14698111123) (lf 14698111123)) (node (lf 136352328261814) (lf 900819985864507432) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 1035944469642133588) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454623) (lf 1008926169741606923) (lf 123708011454623) (lf 123708011454623)) (node (lf 5570617411) (lf 8265042159511796252716) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 5903624711100845686792) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 8191210135125922136086) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 936842191316533274) (lf 1138821)) (node (lf 12013838499) (lf 123154631475296) (lf 12013838499) (lf 12013838499)) (node (lf 1679493) (lf 981879285223211052) (lf 1679493) (lf 1679493)) (node (lf 57731273252903) (lf 7453160220494521352200) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217707533) (lf 3482023) (lf 7305766427282834440228) (lf 42334217707533)) (node (lf 11068532859376786292748) (lf 112162400469046) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 7822320307239519846454) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1071971069651173384) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 15033524320) (lf 114362766786634) (lf 10403094675)) (node (lf 1466419) (lf 819740897712701468) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 954873079279550536) (lf 14564368533) (lf 14564368533)) (node (lf 136905775456473) (lf 936857583540027404) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914654638229) (lf 864791193073483830) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356211759) (lf 1117004865827602472) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832803997) (lf 123153758896224) (lf 14832803997) (lf 14832803997)) (node (lf 3195157) (lf 936857584076898324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3244363) (lf 828753601639006240) (lf 872488965)) (node (lf 1368103) (lf 10469408796) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 100062672109620) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 6125057697579801018376) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 999900283486847014) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 112163608428616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 9150539923744552026166) (lf 6375989319) (lf 6375989319)) (node (lf 202317522370664) (lf 8191020978444014092300) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10182981046450943836164) (lf 981870486713761803) (lf 8560199086184591867974) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 954848891365916700) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716375) (lf 8043735291414593568844) (lf 16577716375) (lf 16577716375)) (node (lf 2105565) (lf 936831195797438484) (lf 2105565) (lf 2105565))) (node (node (lf 4228112411) (lf 1035933476472012864) (lf 4228112411) (lf 4228112411)) (node (lf 864796144030826654) (lf 126450951569448) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070879) (lf 101166210785318) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3473755) (lf 7969885240535582031904) (lf 1105927)) (node (lf 8486322024707295297670) (lf 13422362664) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 109959619084340) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 7969741112153366380552) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695883) (lf 1105931) (lf 7969786166841337839658) (lf 1695883)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 8043681241621995257920) (lf 123709085573321) (lf 123709085573321)) (node (lf 679987) (lf 7453178237092054122508) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 126452897726504) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 94565113888808) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 1117004865827848268) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 7305631310497920057364) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 112157300195339) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 8264961094718503436332) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890896033) (lf 5682227753418909384712) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 7305658333195195957270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205152083120300038) (lf 3424615) (lf 6494019616045590200356) (lf 9740205152083120300038)) (node (lf 10994466657705893576714) (lf 11543593004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 119853881704500) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609002) (lf 114361558433800) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 9731940489) (lf 12886007872) (lf 8560181059691454447664) (lf 9731940489)) (node (lf 3288703017) (lf 15436071014) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 981890278997311552) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 936839991353720844) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888236557) (lf 94566456066059) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819259563) (lf 1035927976698888232) (lf 12819259563) (lf 12819259563)) (node (lf 122610245066955) (lf 116556689129556) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 8191102047635353419796) (lf 3260681) (lf 3260681))) (node (node (lf 123708011454609) (lf 119853881704459) (lf 123708011454609) (lf 123708011454609)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 1892579) (lf 828743704423596040) (lf 1892579) (lf 1892579)) (node (lf 3391797) (lf 8560181045397803286550) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 8191327228716233981974) (lf 155653)) (node (lf 1008911880453079184) (lf 119855828156506) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 1908963) (lf 7969660047360073564168) (lf 1908963) (lf 1908963))) (node (node (lf 109960827576452) (lf 3359083) (lf 7010555471708161441828) (lf 109960827576452)) (node (lf 11745468587) (lf 13422362676) (lf 11745468587) (lf 11745468587)) (node (lf 981897982156300426) (lf 1117015860944044084) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 7969849198544423469064) (lf 7315742797) (lf 7315742797))) (node (node (lf 11879456905) (lf 13691314252) (lf 8781623053369664536624) (lf 11879456905)) (node (lf 3288670225) (lf 819740897712603164) (lf 3288670225) (lf 3288670225)) (node (lf 1728659) (lf 9150593972437638709312) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 828759097855049740) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279038238836817932) (lf 116557292929076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466222563482) (lf 1116998268757737512) (lf 104466222563482) (lf 104466222563482)) (node (lf 999920078253801626) (lf 1008926171754922074) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 7453277320681902964756) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3211591) (lf 1044936278955327514) (lf 1204359)) (node (lf 12013887651) (lf 136347495776267) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 1035922479409578028) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777123) (lf 5903651732698609958920) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017453136196747268) (lf 3424627) (lf 828755801064947750) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 136351656640566) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513101) (lf 7822338321638029361206) (lf 15906513101) (lf 15906513101)) (node (lf 69826438324271) (lf 5903624713299868942348) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 1138794) (lf 127557308973160) (lf 14161207443)) (node (lf 1466531) (lf 8264961085922410414108) (lf 1466531) (lf 1466531)) (node (lf 14564352151) (lf 981894677043822664) (lf 14564352151) (lf 14564352151)) (node (lf 136904835801273) (lf 7969903243938975268876) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117288054694580748428) (lf 100062672109579) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11732417495893667069982) (lf 1117009263874179112) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825498701903) (lf 136347898544234) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 972891878654148628) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 7305676353091263610912) (lf 2483200005)) (node (lf 30239724199971) (lf 116558702215196) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 954868679756480564) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 7453223270889304653832) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385055) (lf 3441021) (lf 7969885243834116915238) (lf 385055)) (node (lf 1433647) (lf 13422641224) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 9150566945342316298294) (lf 14966989007) (lf 14966989007)) (node (lf 974965) (lf 6493929530858903093260) (lf 974965) (lf 974965))) (node (node (lf 116558702747794) (lf 94567060045864) (lf 8560289158177139441734) (lf 116558702747794)) (node (lf 101717107957927) (lf 1035913684658733084) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568620961942) (lf 954875279644983372) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140753327849660) (lf 6272586620770541846548) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 10805829787) (lf 105561572507659) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 900814488306352172) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315872) (lf 114361021456432) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211553) (lf 6493974572352735019030) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1044949473497514016) (lf 1122439)) (node (lf 57727649128487) (lf 15435874344) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012041) (lf 112157300195380) (lf 15638012041) (lf 15638012041)) (node (lf 66527500509225) (lf 7305676339897124077576) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1695903) (lf 10469212171) (lf 936857585553293354) (lf 1695903)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 8486421113790339317824) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7305631306099873546252) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 136347495235595) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 112155286732840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554312) (lf 981901274113589332) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260675) (lf 6125057704176870785044) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293661) (lf 1008922873824018516) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 8265006130714777223212) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397716005191888) (lf 6493884492663606050824) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 936845489583030294) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3244351) (lf 6272613645666841002010) (lf 286731)) (node (lf 2885984291) (lf 123152416636939) (lf 2885984291) (lf 2885984291)) (node (lf 1745091) (lf 954857686116761644) (lf 1745091) (lf 1745091)) (node (lf 1908901) (lf 5682272789415183171592) (lf 1908901) (lf 1908901))) (node (node (lf 352267) (lf 3506539) (lf 7969786163542802956324) (lf 352267)) (node (lf 1417261) (lf 15033172020) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 126452293746740) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 7969885227341442498568) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 14227767307) (lf 1044939579503476798) (lf 14027202705)) (node (lf 106114751766673) (lf 1008892084880736284) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531287650886656082) (lf 105561572851776) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 2039929) (lf 891813890684928012) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638235) (lf 7113965579) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581245) (lf 1008916274136809512) (lf 1581245) (lf 1581245)) (node (lf 14832853205) (lf 1117012562409242714) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 909828289731313684) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3342663) (lf 1044949473094860826) (lf 1335435)) (node (lf 29139809902627) (lf 8456585227) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736546106405347334) (lf 1116987274044571692) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777095) (lf 6051252706886319079432) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 3375481) (lf 7969786164642314584102) (lf 112711552868493)) (node (lf 103915728511141) (lf 116561118134336) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738445) (lf 918834386655871030) (lf 14832738445) (lf 14832738445)) (node (lf 131407076245678) (lf 6493920523659648335884) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 1106046) (lf 1071984267011932264) (lf 1220629)) (node (lf 11363716796102272647188) (lf 864776897476165660) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564253847) (lf 1008916276150272072) (lf 14564253847) (lf 14564253847)) (node (lf 1121531562716496056) (lf 1044949472155336716) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8117414157133615890572) (lf 1116992772475125814) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575607) (lf 119853881704488) (lf 12953575607) (lf 12953575607)) (node (lf 12913153249393756454942) (lf 666609718516678668) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162395) (lf 8191327227616722354196) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122437) (lf 3490133) (lf 891813892027105312) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 10469851164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 105561572507700) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 8781388844198808289288) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 3359103) (lf 1044949473900167206) (lf 1187979)) (node (lf 7449485359) (lf 119860458373196) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 9150593966940080570422) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 936831195260567564) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 100064618266664) (lf 1044953874765250648) (lf 1237015)) (node (lf 135802505339063) (lf 819749693805658152) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 981896877409255500) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 7969687075554907602964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671579287) (lf 1117002668079775816) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 1008900880973856812) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 13960151163) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 936836693489877014) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3440993) (lf 6494001601647080685604) (lf 1122313)) (node (lf 57727112224777) (lf 11543150636) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 1008922871206674484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 936845488643506184) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140957193) (lf 1138728) (lf 972878686393663536) (lf 1140957193)) (node (lf 16040583343) (lf 14630764634) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 8265096213702441074752) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 828752500785184780) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 94561490010123) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886417590) (lf 126450682724392) (lf 12886417590) (lf 12886417590)) (node (lf 50033349713947) (lf 1008922871877861460) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8191093040436098662420) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516225552) (lf 1117009263874179083) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 7527172396562072010796) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397715736690848) (lf 7969624018563054534664) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3457325) (lf 999900282413105174) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3375425) (lf 7305649328194964455450) (lf 548899)) (node (lf 6644097059) (lf 123153758814215) (lf 6644097059) (lf 6644097059)) (node (lf 1646725) (lf 8486484153190006341676) (lf 1646725) (lf 1646725)) (node (lf 61029942616163) (lf 6493929528659879837704) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1400971) (lf 3408241) (lf 972878685588357156) (lf 1400971)) (node (lf 26941055082509) (lf 1032244) (lf 26941055082509) (lf 26941055082509)) (node (lf 182526178598924) (lf 8043645207327418089526) (lf 182526178598924) (lf 182526178598924)) (node (lf 1957999) (lf 7969903241739952013320) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 14630871130) (lf 999907981276201030) (lf 1812111379)) (node (lf 864788446912544912) (lf 6715389547731715719196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564368595) (lf 918844283602698312) (lf 14564368595) (lf 14564368595)) (node (lf 1693419988130267224) (lf 7305766414088694906892) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 103914386186381) (lf 9060728884) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 981896874993221672) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 9150621011627589025888) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 7305766418486741418004) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3490121) (lf 7305649331493499338784) (lf 1597603)) (node (lf 11611185315) (lf 136348771008632) (lf 11611185315) (lf 11611185315)) (node (lf 127007486189767) (lf 981884780365135924) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 7305631303900850290696) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 909828290939273254) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 12885770304) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 7449976881) (lf 7453151215494289850380) (lf 7449976881) (lf 7449976881))) (node (node (lf 46732801187861) (lf 85770967089180) (lf 972891881472720958) (lf 46732801187861)) (node (lf 30239992635415) (lf 918820093004709916) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161600663) (lf 1117002666804592712) (lf 14161600663) (lf 14161600663)) (node (lf 1007725) (lf 6124994653782087483412) (lf 1007725) (lf 1007725))) (node (node (lf 4228128799) (lf 918839882200645643) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 123152416636968) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 101165002874900) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 8781695095570539806740) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 1044936279357980704) (lf 11074183301)) (node (lf 1035923583015338118) (lf 426024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013063) (lf 1008916274136809524) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274569) (lf 7305658325498614562824) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695889) (lf 3473791) (lf 8781695105466144456742) (lf 1695889)) (node (lf 4228243495) (lf 136353133035596) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 1116992771199942710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007667) (lf 6125012663782550487052) (lf 1007667) (lf 1007667))) (node (node (lf 1252030385236402182) (lf 109960491499560) (lf 1071984268622545000) (lf 1252030385236402182)) (node (lf 105015642841239) (lf 981879282806915112) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1035940071595622476) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 6125039689778361270292) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579351) (lf 1008918475777507404) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 7379517379178834346028) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025113761) (lf 127557308473448) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 936838892513165334) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3539297) (lf 7969741127546529169444) (lf 9740205138888510980100)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 116556688949300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 855785093397463048) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 3288473609) (lf 1105972) (lf 936857585955946544) (lf 3288473609)) (node (lf 3288719401) (lf 15033417824) (lf 3288719401) (lf 3288719401)) (node (lf 5704933443) (lf 954868682575216704) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079))) (node (node (lf 8043492070650799079562) (lf 94565113888779) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16644571321) (lf 918834384642424872) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 9150621005030519259220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 7305658332095684329492) (lf 3178761) (lf 3178761))) (node (node (lf 106113677893777) (lf 1008926172627337306) (lf 106113677893777) (lf 106113677893777)) (node (lf 6644359235) (lf 900814490588217388) (lf 6644359235) (lf 6644359235)) (node (lf 6913024067) (lf 6051198663690790535176) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 936857584211116054) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 7305703371390492999706) (lf 1204357)) (node (lf 15235063971) (lf 126453166194790) (lf 15235063971) (lf 15235063971)) (node (lf 1745029) (lf 8486511174787770613804) (lf 1745029) (lf 1745029)) (node (lf 65428391780423) (lf 936831194992132104) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 42334217805837) (lf 3506545) (lf 936857585150640164) (lf 42334217805837)) (node (lf 11068532857727317475340) (lf 116560447045686) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832738507) (lf 8043681236124437119030) (lf 14832738507) (lf 14832738507)) (node (lf 8523735119) (lf 8560262102494514708488) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 15436144742) (lf 972888582535184458) (lf 12013707411)) (node (lf 3691421747) (lf 954848888547082268) (lf 3691421747) (lf 3691421747)) (node (lf 14832803989) (lf 9150539933640156676168) (lf 14832803989) (lf 14832803989)) (node (lf 136905775325369) (lf 7969885229540465754124) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914654638221) (lf 900819990092513334) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956087) (lf 981901273039798312) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738461) (lf 1117015861346893920) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 8191246162823429537812) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3375437) (lf 7305658338692754096160) (lf 1409359877)) (node (lf 25841275035683) (lf 100066027552796) (lf 25841275035683) (lf 25841275035683)) (node (lf 8486430125394151096454) (lf 1116992771199516724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 6272631650169745866760) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 1044936279760633894) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 116561655005256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 954863185017077814) (lf 7449731143) (lf 7449731143)) (node (lf 1657385143260479536) (lf 8559955859918876213260) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 117108525670547) (lf 1035913685531148316) (lf 972891882009591878) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 981870487788011548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568621060294) (lf 8265096220299510841420) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105533) (lf 8191029990041315360788) (lf 2105533) (lf 2105533))) (node (node (lf 6375596059) (lf 1035933476740448320) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 126452293746728) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 101166210834470) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473693) (lf 7305604289999667413014) (lf 3473693) (lf 3473693)))) (node (node (node (lf 73735) (lf 3490139) (lf 8560181050895361425440) (lf 73735)) (node (lf 26940786663461) (lf 13690830888) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638077641) (lf 954875276826345524) (lf 15638077641) (lf 15638077641)) (node (lf 57731273269289) (lf 8560036922513145774088) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302663) (lf 100064618266635) (lf 8560081977201117233194) (lf 1302663)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 900825487046672448) (lf 123709085556937) (lf 123709085556937)) (node (lf 111830139851395718072385586) (lf 936833394283855884) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282224791) (lf 126453166161960) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 1116987273641295912) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 112158642618444) (lf 16711950553) (lf 16711950553)) (node (lf 3187075) (lf 936836693355659284) (lf 3187075) (lf 3187075))) (node (node (lf 35736342749213) (lf 112159515033676) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557105825) (lf 819749697295401004) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345441489) (lf 5903588682303826657288) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457321) (lf 936839992024809494) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79174032212100) (lf 3457383) (lf 828755800930730020) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 136350985551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410282221763) (lf 1117012562409111604) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261412394) (lf 999900281473581064) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10805715085) (lf 12885426187) (lf 972891880533196848) (lf 10805715085)) (node (lf 35737416605713) (lf 16643981418) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 9150566950839874437184) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 7969741114352389636108) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 105562176487476) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819259547) (lf 100062672109608) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066907) (lf 1117009264277127252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 8560036929110215540756) (lf 3293449) (lf 3293449))) (node (node (lf 864779649745649808) (lf 119856096428122) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1859779) (lf 8043699245025388494892) (lf 1859779) (lf 1859779)) (node (lf 1859779) (lf 7010429355525432049672) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 936859783234404374) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 8560262110191096102934) (lf 286725)) (node (lf 1008911880453062800) (lf 119855223881739) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 918828890439909420) (lf 15235375299) (lf 15235375299)) (node (lf 1941731) (lf 8191020976244990836744) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3391851) (lf 7305703376888051138596) (lf 1138699)) (node (lf 11611234467) (lf 13690830900) (lf 11611234467) (lf 11611234467)) (node (lf 981896882577490058) (lf 123153758814260) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 8781505937789120135176) (lf 7315742765) (lf 7315742765))) (node (node (lf 14026940553) (lf 13690830859) (lf 8781695110963702595632) (lf 14026940553)) (node (lf 4362477585) (lf 918820090991149084) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 1008911878103760960) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 7305703363693911605260) (lf 2023655) (lf 2023655))) (node (node (lf 1279039888305586188) (lf 119852807651339) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 104466222497946) (lf 105561572507688) (lf 104466222497946) (lf 104466222497946)) (node (lf 990912328639266970) (lf 1035947768177016922) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 936845489448812564) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3227975) (lf 8191210137324945391642) (lf 1335431)) (node (lf 15235113123) (lf 136348770959466) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 1035922480751755308) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608643271) (lf 6493947543058389352456) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 86321394720901) (lf 3473779) (lf 828759099599880230) (lf 86321394720901)) (node (lf 95119232770189) (lf 12214845494) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 8043699250522946633782) (lf 14027432077) (lf 14027432077)) (node (lf 69826438291535) (lf 6051198665889813790732) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 16644104312) (lf 130855843856494) (lf 12013756563)) (node (lf 1466515) (lf 8486322014807327686684) (lf 1466515) (lf 1466515)) (node (lf 14967054535) (lf 9150566955237920948296) (lf 14967054535) (lf 14967054535)) (node (lf 1153058410315186392) (lf 8191264172823892541452) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8117414157133615939732) (lf 1116992771199516679) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11732696719620923834398) (lf 116556688949288) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825498701855) (lf 747672312786239496) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277079) (lf 999913476418420756) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 7305703374689027883040) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 119857237147676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 981890277923356724) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394278) (lf 936838891573641224) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647199) (lf 3473789) (lf 8191246172719034187814) (lf 647199)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 981884782781349942) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 828744804203675660) (lf 958563) (lf 958563))) (node (node (lf 116558232961156) (lf 3489988615) (lf 1044949476316086346) (lf 116558232961156)) (node (lf 101717107957911) (lf 1116978477548781596) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568218308758) (lf 8265123241897275113548) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 69826975096895) (lf 828747003763834900) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805829783) (lf 954873081225707592) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 918828887084269612) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 972874284790382640) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244321) (lf 828750302432985110) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3342687) (lf 8191327234213792120864) (lf 1237127)) (node (lf 57727112241161) (lf 868392) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 1117004865827602484) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757367775272) (lf 828759097586614280) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1695919) (lf 10470121500) (lf 855785096081817648) (lf 1695919)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 918839884214009920) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 936836692818788364) (lf 1859763) (lf 1859763))) (node (node (lf 10404368998033136959498) (lf 136348770959400) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651826838) (lf 116553870114856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293649) (lf 116555346771979) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545776) (lf 864785693569187884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8302034753247350751392) (lf 828739306377019400) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375405) (lf 7969786155846221561878) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3277119) (lf 7305631313796454940698) (lf 548875)) (node (lf 3422855203) (lf 1117015860944044039) (lf 3422855203) (lf 3422855203)) (node (lf 14295867593) (lf 9150539918246993887276) (lf 14295867593) (lf 14295867593)) (node (lf 1941669) (lf 5903633718300100444168) (lf 1941669) (lf 1941669))) (node (node (lf 614411) (lf 3539307) (lf 8560081973902582349860) (lf 614411)) (node (lf 26941055131685) (lf 15435874356) (lf 26941055131685) (lf 26941055131685)) (node (lf 182526178598986) (lf 136347495776308) (lf 182526178598986) (lf 182526178598986)) (node (lf 1941709) (lf 8191246156226359771144) (lf 1941709) (lf 1941709))) (node (node (lf 7674638256168252833928) (lf 14228217940) (lf 1071961177267748926) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 1035913683047612444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623764) (lf 7822338331533634011208) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13872496543863466164312) (lf 114361558466572) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86322065875085) (lf 136348502523956) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548461) (lf 1035937872303685672) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 119855224012890) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 114361558532116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3408201) (lf 1071971070859132954) (lf 1597579)) (node (lf 29140078338083) (lf 9329164394) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 900819985864507444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777063) (lf 6125039683181291503624) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 3408249) (lf 8560081975002093977638) (lf 95118293049477)) (node (lf 97318390243469) (lf 119859653066816) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480269) (lf 9150503894947532996662) (lf 15906480269) (lf 15906480269)) (node (lf 16040706222) (lf 828743704692031500) (lf 16040706222) (lf 16040706222))) (node (node (lf 29139004465171) (lf 1032203) (lf 936857586895470654) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 7527172387765978988572) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16577667223) (lf 1035937872572366920) (lf 16577667223) (lf 16577667223)) (node (lf 1040507) (lf 8191327223218675843084) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 100064618856502) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1117012562409111592) (lf 12953575599) (lf 12953575599)) (node (lf 12913288357932668928030) (lf 666609718919331852) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195163) (lf 8560262109091584475156) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 114361558630432) (lf 10000375941)) (node (lf 100617059360931) (lf 136349911810076) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270279) (lf 918844280247222324) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 6272640657369000624136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 3383707) (lf 1071971071664439334) (lf 1187975)) (node (lf 3154468903) (lf 123158993305676) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 1008906380545622070) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 7969669056758351577100) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 100059182333963) (lf 1071975472529522776) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 864785690750451752) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 1008918473831350348) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 8191048004439824875540) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095707) (lf 109960223506504) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 94565113954348) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490649) (lf 114362497851462) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309861) (lf 8191075027137100775446) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134925950981) (lf 3473761) (lf 828753601907441700) (lf 40134925950981)) (node (lf 57727649128457) (lf 105564659515436) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 1035944469373550644) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 7969786148149640167432) (lf 16712016073) (lf 16712016073))) (node (node (lf 2214731789) (lf 11543830572) (lf 1044936280431722544) (lf 2214731789)) (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 8486457142587358347328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958549) (lf 936838891842076684) (lf 958549) (lf 958549))) (node (node (lf 14698127515) (lf 864785690750451719) (lf 14698127515) (lf 14698127515)) (node (lf 136352328261814) (lf 7113965608) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 9150593983432754987092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 8560027921910960783380) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910173) (lf 116556688949259) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 9445746396616225063072) (lf 5534689829625983565832) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522861) (lf 1044936278686892054) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 123154363039840) (lf 11208532131) (lf 11208532131)) (node (lf 1745101) (lf 981879283881033772) (lf 1745101) (lf 1745101)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 3441009) (lf 1044936279626416164) (lf 1663115)) (node (lf 11068262641749675245580) (lf 105565330604086) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027432139) (lf 864791192469504054) (lf 14027432139) (lf 14027432139)) (node (lf 7449960551) (lf 972891877848842248) (lf 7449960551) (lf 7449960551))) (node (node (lf 1812127763) (lf 15033491552) (lf 1044943977549987910) (lf 1812127763)) (node (lf 105564995960976) (lf 7527046286976412385308) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916693) (lf 8043735289215570313288) (lf 14295916693) (lf 14295916693)) (node (lf 141303956300009) (lf 7453340366678639755276) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 121506572230797) (lf 8456142859) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 1008918473160097832) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1035951068054077536) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 8560145015501272629268) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 936838893184253984) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 10469310492) (lf 11611185285) (lf 11611185285)) (node (lf 15503794375) (lf 1008906378532012084) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 936836692550352904) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 114361558679590) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 8486457137089800208438) (lf 6375989323) (lf 6375989323)) (node (lf 7449944113) (lf 936830095748923404) (lf 7449944113) (lf 7449944113))) (node (node (lf 46732801122309) (lf 900805696709787676) (lf 8560262132181328658494) (lf 46732801122309)) (node (lf 34638307581975) (lf 918820094346887196) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 109959619362888) (lf 16577716423) (lf 16577716423)) (node (lf 208915397509228) (lf 6493929535256949604372) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6375612447) (lf 981890277923356679) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 1117015860944044072) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 114359142408212) (lf 15101321423) (lf 15101321423)) (node (lf 3375389) (lf 5903651740395191353366) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1220741) (lf 3391835) (lf 7305766425083811184672) (lf 1220741)) (node (lf 1035927981061849222) (lf 12214255656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035271) (lf 109958276907060) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274537) (lf 7453232278088559411208) (lf 7047274537) (lf 7047274537))) (node (node (lf 1302667) (lf 3506559) (lf 828759099868315690) (lf 1302667)) (node (lf 7449468967) (lf 13691240524) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 100064014712886) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 112155286634507) (lf 8560289168072744091736) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 1008900880973791272) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 9150621000632472748108) (lf 14564368585) (lf 14564368585)) (node (lf 17248821441) (lf 6272613642368306118676) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 1008918476045942860) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 7527091331768779194412) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490593) (lf 5460866824533992112136) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260711) (lf 7969732112650693017622) (lf 3260711) (lf 3260711)))) (node (node (node (lf 79791760605864921497911300) (lf 3359079) (lf 8560036937906308562980) (lf 79791760605864921497911300)) (node (lf 25841543503907) (lf 123156845821996) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291179273090748661770) (lf 1008926169741606964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 891813890416492552) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 1138740) (lf 7969885249331675054128) (lf 3288604689)) (node (lf 4362477615) (lf 15435907174) (lf 4362477615) (lf 4362477615)) (node (lf 5704933395) (lf 8265123235300205346880) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 7305658327697637818380) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 1116987273641295883) (lf 1286173) (lf 1286173)) (node (lf 12819341467) (lf 981884780365135912) (lf 12819341467) (lf 12819341467)) (node (lf 121510733439179) (lf 1035944470984310868) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 936839991890591764) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 119853881704455) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630403) (lf 9150485875051465343020) (lf 1630403) (lf 1630403)) (node (lf 7181459523) (lf 6124985639985762959368) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 7969885235038023893014) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 936845489851465754) (lf 1335429)) (node (lf 11476983971) (lf 1117019160485757030) (lf 11476983971) (lf 11476983971)) (node (lf 954875284611940484) (lf 1008900881645305900) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61029808136231) (lf 7969669054559328321544) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 3539313) (lf 972891879727890468) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 119858981978166) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15906480331) (lf 8265042165009354391606) (lf 15906480331) (lf 15906480331)) (node (lf 8523735087) (lf 8781695088973470040072) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 15435874315) (lf 1044946176573243466) (lf 14161191059)) (node (lf 1499315) (lf 7379517370382741323804) (lf 1499315) (lf 1499315)) (node (lf 990910679573217428) (lf 954873080621727816) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303956185305) (lf 8191246158425383026700) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506840682637) (lf 981884783385329718) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823350956079) (lf 1008922871206674472) (lf 69823350956079) (lf 69823350956079)) (node (lf 8265136760400524181660) (lf 1117019159479009382) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293461) (lf 936859783100186644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 936839992695898144) (lf 2483101701)) (node (lf 30239321546787) (lf 105563585773596) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646665) (lf 100064014286900) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 6493992579054663139336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 3375485) (lf 1071957877524906022) (lf 253969)) (node (lf 8707709976289488486540) (lf 119860189937736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 8265123229802647207990) (lf 7449862223) (lf 7449862223)) (node (lf 202317522370608) (lf 8781316788803793485836) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 117108525670533) (lf 85769020735499) (lf 1044949476047650886) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 9150566931048665137180) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917878626533526) (lf 8486457149184428113996) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1941725) (lf 8559964871516177481748) (lf 1941725) (lf 1941725))) (node (node (lf 4228112407) (lf 105560230330379) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 136347495776296) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 101166881873968) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 936833394954944534) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3539291) (lf 936859783905493024) (lf 188423)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 981896874993221684) (lf 14027399305) (lf 14027399305)) (node (lf 8121032777) (lf 8781397851398063046664) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 105562176487435) (lf 972878685991010346) (lf 1433735)) (node (lf 12819243183) (lf 14227947604) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 7822338327135587500096) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023651) (lf 6051252709085342334988) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 7113867275) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 94566456066088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 1117004866230616140) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 7969714097152671875092) (lf 3195139) (lf 3195139))) (node (node (lf 53328528793629) (lf 112159246762060) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288670369) (lf 9150404810258172526636) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 6051162634893771505672) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162411) (lf 7969741119849947774998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900799099506311300) (lf 3539303) (lf 7305676355290286866468) (lf 900799099506311300)) (node (lf 10994736874783114616842) (lf 11543756844) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410416439491) (lf 119855223881780) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288167125515646877738) (lf 1044936277747367944) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 11879456909) (lf 12886040640) (lf 1071971072335527984) (lf 11879456909)) (node (lf 4362477613) (lf 1032298) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 981890280339488832) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 828755799320117260) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 105557411659787) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819194011) (lf 954868679756480552) (lf 12819194011) (lf 12819194011)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 8560054943508725055508) (lf 3326217) (lf 3326217))) (node (node (lf 1008894837821505680) (lf 1117012562409111559) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624729795) (lf 8265060173910305767468) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 7305577260705321746440) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 972891878788366358) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 6051252716781923729434) (lf 548869)) (node (lf 1335331) (lf 119856096591962) (lf 1335331) (lf 1335331)) (node (lf 1646787) (lf 8043735273822407524396) (lf 1646787) (lf 1646787)) (node (lf 1859749) (lf 8559955857719852957704) (lf 1859749) (lf 1859749))) (node (node (lf 106507) (lf 3441003) (lf 7453277329477995986980) (lf 106507)) (node (lf 11745452195) (lf 14227767348) (lf 11745452195) (lf 11745452195)) (node (lf 981897982089117834) (lf 126450951569460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 893005) (lf 7453376393276635529224) (lf 893005) (lf 893005))) (node (node (lf 11879587985) (lf 14227767303) (lf 891817192172601406) (lf 11879587985)) (node (lf 91880723694654925561987088) (lf 954848888546983964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1035933474525855808) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7969786150348663422988) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 123154362794036) (lf 88521223397525) (lf 88521223397525)) (node (lf 103366039781530) (lf 918844280247222312) (lf 103366039781530) (lf 103366039781530)) (node (lf 999919527894007962) (lf 9150621008329054142554) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 7969786154746709934100) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3260743) (lf 936857584479551514) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8456585223) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1116987273641803820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 7305604282303086018568) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95118293082253) (lf 3506547) (lf 7305703377987562766374) (lf 95118293082253)) (node (lf 130303739125925) (lf 109964048269376) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301325) (lf 8265060179407863906358) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040902862) (lf 6124985642184786214924) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 16643981323) (lf 1044953873154637912) (lf 14161240211)) (node (lf 1387172460461703204) (lf 819740901202378780) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967054487) (lf 981894678385999944) (lf 14967054487) (lf 14967054487)) (node (lf 1153058410315186360) (lf 8781559983183671934988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 1116992772206690358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96114251527134608588390430) (lf 1008926169741606952) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451407) (lf 891787500862357512) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 1044949472692207636) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 936845490254118944) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 123155772080156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237858288345158) (lf 1008911876090232884) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 8781695141208057757862) (lf 7969732104954111623176) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647215) (lf 3506557) (lf 8560181054193896308774) (lf 647215)) (node (lf 3288719399) (lf 13422805064) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8486511180285328752694) (lf 13893198023) (lf 13893198023)) (node (lf 958547) (lf 7305586270103599759372) (lf 958547) (lf 958547))) (node (node (lf 954848892909928580) (lf 3489988619) (lf 8191327257303536304202) (lf 954848892909928580)) (node (lf 105015777091751) (lf 85770363551772) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 981896876067078220) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 7305604288900155785236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819112095) (lf 1035937874518523976) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 954857684640104492) (lf 106115691421881) (lf 106115691421881)) (node (lf 193520556769312) (lf 1071953476190060592) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277089) (lf 7010483406417541988374) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3375457) (lf 8560262115688654241824) (lf 1368199)) (node (lf 26940786647049) (lf 16643981352) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 112158642372660) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016103) (lf 7305703361494888349704) (lf 16712016103) (lf 16712016103))) (node (node (lf 7600842271574581133446) (lf 1105960) (lf 891813893100847152) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 14630600794) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 918839885556187200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 7969714092754625363980) (lf 1728691) (lf 1728691))) (node (node (lf 10671595675) (lf 9060728872) (lf 10671595675) (lf 10671595675)) (node (lf 9076653868811560468630) (lf 119852807651368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 981901275455766612) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 828752501322055700) (lf 3350935) (lf 3350935))) (node (node (lf 10625612834976808796176) (lf 116557561544788) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933595545760) (lf 9150449846254446313516) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 7305541231908302716936) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391789) (lf 114361558548502) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3309887) (lf 936836693758312474) (lf 286739)) (node (lf 2886000675) (lf 1117015861950873696) (lf 2886000675) (lf 2886000675)) (node (lf 1679561) (lf 954857687458938924) (lf 1679561) (lf 1679561)) (node (lf 129757943185572) (lf 6051207670890045292552) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1155211) (lf 3285391) (lf 8781442902787499622436) (lf 1155211)) (node (lf 26941055131661) (lf 868404) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495254455082893324) (lf 8456585268) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1941677) (lf 8560181037701221892104) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 14630838362) (lf 114362498351174) (lf 1204243)) (node (lf 105564995961004) (lf 85769020833820) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531287650685304852) (lf 8265060189303468556360) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1693419988264583272) (lf 972878683977744396) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914386186389) (lf 136347495333899) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548445) (lf 109958276907048) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 1117012562812010586) (lf 14832853149) (lf 14832853149)) (node (lf 3260687) (lf 1044936278552674324) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3424585) (lf 6125057710773940551712) (lf 1335443)) (node (lf 29140078370853) (lf 136348502573176) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512067) (lf 918834384642424884) (lf 13490512067) (lf 13490512067)) (node (lf 135805324288199) (lf 6493974564656153624584) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835717) (lf 3424633) (lf 855785095410728998) (lf 112711552835717)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 918834387998048310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 7010429357724455305228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 85771235426332) (lf 7969885257028256448574) (lf 46732801122323)) (node (lf 1499191) (lf 900805694495195164) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 9150620998433449492552) (lf 14967005383) (lf 14967005383)) (node (lf 1007723) (lf 5903633724897170210836) (lf 1007723) (lf 1007723))) (node (node (lf 2214846491) (lf 100064014286859) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 119855223881768) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357382577569822) (lf 114358605537292) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 8781623037976501747732) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 972878685319921696) (lf 11074117765)) (node (lf 127005875298467) (lf 10470015004) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 954873077803057204) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 6494001586253917896712) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 3408255) (lf 8191327237512327004198) (lf 1302673)) (node (lf 4228243499) (lf 126457528238156) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 1035927976967716918) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 8191029985643268849676) (lf 974899) (lf 974899))) (node (node (lf 1252017190627065862) (lf 105562176487464) (lf 1044957173300133982) (lf 1252017190627065862)) (node (lf 135802102669479) (lf 918828887084204072) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769417) (lf 9150593979034708475980) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544365527102) (lf 8559982885914686996500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966579355) (lf 109959619084299) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 1116987273641361452) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179297) (lf 118761215402072) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 6493992586751244533782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 7305658340891777351716) (lf 40134926016521)) (node (lf 10920940892388331929636) (lf 109962706092076) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 58829174317131) (lf 116555346772020) (lf 58829174317131) (lf 58829174317131)) (node (lf 136355080093896) (lf 8560081958509419560968) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288473613) (lf 11543085067) (lf 1071957878195994672) (lf 3288473613)) (node (lf 35737416622125) (lf 15033253984) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 954868681233039424) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 7969732107153134878732) (lf 958517) (lf 958517))) (node (node (lf 14698143899) (lf 1035922481624170540) (lf 14698143899) (lf 14698143899)) (node (lf 16644513974) (lf 136347495333928) (lf 16644513974) (lf 16644513974)) (node (lf 12765696389844703002650) (lf 1008922873220038740) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954589) (lf 1008926172358901850) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 8043681230626878980140) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 5682263782215928414216) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 7305766419586253045782) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7969741122048971030554) (lf 1106053)) (node (lf 11476967587) (lf 123153758814219) (lf 11476967587) (lf 11476967587)) (node (lf 14295867525) (lf 9150566939844758159404) (lf 14295867525) (lf 14295867525)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 3457393) (lf 1071957877390688292) (lf 1155085)) (node (lf 11068532859376786292772) (lf 109963377180726) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301387) (lf 7527172402059630149686) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735147) (lf 1044949471886901256) (lf 8523735147) (lf 8523735147))) (node (node (lf 10134659219) (lf 15033171979) (lf 1071965575314260038) (lf 10134659219)) (node (lf 105564995944592) (lf 774704904928591900) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832836821) (lf 8265096218100487585864) (lf 14832836821) (lf 14832836821)) (node (lf 141303956299961) (lf 7453376395475658784780) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88521223348365) (lf 9329164340) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 112157300195368) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1117015860944126048) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 7453376399873705295892) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3195211) (lf 6494001599448057430048) (lf 1089541)) (node (lf 94569074278532) (lf 94568469331996) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 1035927976698888244) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 7969714090555602108424) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 972878685722574886) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 12885934144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 954863183674900534) (lf 7449731147) (lf 7449731147)) (node (lf 7315726385) (lf 7969660049559096819724) (lf 7315726385) (lf 7315726385))) (node (node (lf 10182836931262867980292) (lf 918820090991050763) (lf 7969903275824812474438) (lf 10182836931262867980292)) (node (lf 65425170161703) (lf 954848890023739420) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 1117002667207360584) (lf 14966907031) (lf 14966907031)) (node (lf 2105581) (lf 7305586274501646270484) (lf 2105581) (lf 2105581))) (node (node (lf 2080595991) (lf 981890281211904064) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 123153758814248) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 1044916485665652756) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1351813) (lf 3440987) (lf 936857584882204704) (lf 1351813)) (node (lf 1035927981531652230) (lf 12885426216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 1117002666804314164) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 936839991085285384) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433739) (lf 3539327) (lf 7305703380186586021930) (lf 1433739)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1116992771602710582) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 7305604284502109274124) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 123154362794024) (lf 8781650096957661364312) (lf 100615985488019)) (node (lf 105015642742935) (lf 1035922479140667432) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 1035940072937799756) (lf 16711885013) (lf 16711885013)) (node (lf 141303889002688) (lf 828750302298767380) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8191210140627843104918) (lf 112159246598220) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557171377) (lf 8043600165833586163756) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890961617) (lf 5534653800828964536328) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 828753600967917590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205152082650513412) (lf 3408231) (lf 8781397866791225835556) (lf 9740205152082650513412)) (node (lf 58826892337187) (lf 126455380754476) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 1035947767908483124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 909828288926007304) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10035244966473436856328) (lf 12214919222) (lf 8191246178216592326704) (lf 10035244966473436856328)) (node (lf 35737416605737) (lf 136354877866086) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 8486484164185122619456) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 7453232280287582666764) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236565) (lf 1116987274916986924) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684976283) (lf 1008906378532012072) (lf 12684976283) (lf 12684976283)) (node (lf 121510733439131) (lf 1117009263874359380) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 119855827992666) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663171) (lf 900814491930394668) (lf 1663171) (lf 1663171)) (node (lf 7181459491) (lf 6493920521460625080328) (lf 7181459491) (lf 7181459491)) (node (lf 3375413) (lf 8191246163922941165590) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 7969786158045244817434) (lf 1597573)) (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 8191029983444245594120) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000833945388945089052676) (lf 3359091) (lf 8191327236412815376420) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980237) (lf 9150485880549023481910) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324327) (lf 5534689831825006821388) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 1106026) (lf 118761215950936) (lf 10403111059)) (node (lf 12282388643) (lf 7527091322972686172188) (lf 12282388643) (lf 12282388643)) (node (lf 14967054547) (lf 8265123239698251857992) (lf 14967054547) (lf 14967054547)) (node (lf 141303956185273) (lf 8560181039900245147660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386137229) (lf 1035927978913873974) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956063) (lf 1035944469373550632) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826911) (lf 126452293779558) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8191264177221939052564) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 7969741125347505913888) (lf 1409392645)) (node (lf 30239724216359) (lf 109961632350236) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 900825483422728244) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 828752500516749320) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3391869) (lf 7969849215037097885734) (lf 385041)) (node (lf 8707709974640019669132) (lf 123158724870216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 8486484158687564480566) (lf 14027448523) (lf 14027448523)) (node (lf 202317522337840) (lf 5903633720499123699724) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 85771907383428) (lf 1116978477548142603) (lf 1071971073811923014) (lf 85771907383428)) (node (lf 11437512780695877238806) (lf 1008892085552283676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568621060246) (lf 954875278302806092) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1941693) (lf 6051225691885624573972) (lf 1941693) (lf 1941693))) (node (node (lf 6375596055) (lf 1116998269764829248) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 136347898544168) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 101166881923120) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522845) (lf 8191048005539336503318) (lf 3522845) (lf 3522845)))) (node (node (node (lf 319495) (lf 3211615) (lf 8560199065293870940192) (lf 319495)) (node (lf 57727112241189) (lf 14630469672) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638143177) (lf 1008918473160097844) (lf 15638143177) (lf 15638143177)) (node (lf 8121032745) (lf 6494019600652427411464) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695879) (lf 10469212167) (lf 1044936280029069354) (lf 1695879)) (node (lf 16040468655) (lf 136353669906516) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 8043699256020504772672) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 6125039685380314759180) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 9329000488) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 100059182432296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 8265123246295321624660) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 8191075026037589147668) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 112158642372619) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197695665) (lf 7822284272944942678060) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 6124949611188743929864) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195179) (lf 828759098526138390) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900799099506311300) (lf 3178857) (lf 8560054952304818077732) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 12214255668) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043708269824413548682) (lf 1035951066443415604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1071957875511640072) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 13422878792) (lf 8191327243009885143088) (lf 14026940557)) (node (lf 3288702993) (lf 16644030584) (lf 3288702993) (lf 3288702993)) (node (lf 1794259) (lf 8486511185782886891584) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 7453250294686092181516) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635348) (lf 109960223064116) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12013887643) (lf 981890277923356712) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867210) (lf 1008926170412744794) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079196) (lf 1117012562409111563) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161600707) (lf 8486421102795223040044) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7453151213295266594824) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 999913476552638486) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p38995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fca968c0f104c20b1c3eb52cf835a033c0708747074e0eec18a52cd81c60384921c62d0d611f5e02d926f10c61f5c122800f000a490a937c05b0ef61e9c9375263a4c60922965c05b02a54b263a383a6901b223c40652c785160c32962d2690f5d494600a80c924a21d723f1c8630fc54b0e07284ea9057204441552c187960c523b3c76701914afe10b82368f171e2c0645259842a496295ec7770f0548ae033922a84f3022c13c529b8dd64a6a95dc2f707894ae602d80f10362079c0a692b7a4d21f1295ac6670e4d4796031804723c94ace08383148f0f1f8c4318786a563041c957c2db06294ab637992ab8b42201a93fc08f01fa0ab493f52a9951e4a9e56e813314954a9616d8250a5471c3c950c735115a230445f529f8ffa1f6e44c87da8edb1db4425522b85b648aa276c4ed0b854a76114860ea5371bcc3875299919e21564608854a52f199c30751d186020efa457c8b1115d1e463c880c8908b230442247dd8fba474418352958aa6147290ac4c50d59232e46688cb24294a4e26280e6a47301940e892388d4b017c3c787d501921a94125529191721f723e9c8a90fa54a3e3e2877791521dda941c05f04c24a0a946c05d029d4a2e02e8154a51304242ee8202a50f1bbc19392130e1d4a1602391c4a50700ec038478191761e028bfc6db0e6a45fc44f474d8ee21d32940c6eb0ee2485293fc04f016549d6045805f041e49d413d87d10fbf22ec3ef5263a4c61f4a93ec1f707d5498602f92748f9f06bc0bc80c9013e1d9e3c488b90efd1d9641580c90ece1e4a3adc7cf0fae1d6c3b287731052498293dc78d01911d8606487890f1a1d6c3b08773104a49869308074a4f322a441252778fae218c4145275841e091a939c61d24e30fbc216526f80e2000c0a6526d809246a23f8c09d060e1e0445d87f0a4d7025425f80e6a4cb4994064526991521e8a933c69714d149963d1926391521e320aac0c90f1a1d843d181548feb1d943fa5261800e109a92fc215009e08da3cfc8b90f3d492e02e924aa4bb017401e80f124b701c4917c0c9245e1dca92cc2e700ce0d1c12847b1911e1ec291fd23f0f9d495e0db814ca4ab0b9c1b1525391721f3a3d6c8bb0f59208645c8820a4a322ec3c5524f8f8207a2926c0f503ce032491787c0a4970454924c0c90f1a1d843d1814ea48f03e403d5245822e05723d2c7a5111e1f52921c14d00e249063cf923f91721dca3ccc8bb0f3148f63b287d6a477233c442c8c1110948e61a4815ca46f0b7407e8310a46b1f5c06487650f2148ce2308080a463083c12247ef860e03243f7922f91721e22916c06705ce48ae10a82508103018c04052298a320512913c06705ce085412948978d761dae3b58896a44b1bcc3a59167a2ce1c32911c01f006608da8c6c04b2319488637c921f8e961dc64658771117b22f439a51e5820201ea8b4c6f322d1201e2a7865d23c91dbe3b78806a43b155c394521b843e088437451ef8726166c8f752198cd61c923b6c76d1169485e37a86570e1948563799202a42722b43fcc8c10ff11da64578769102e0efa902c7350b8a481445f52118e061d4c1b48728a41f206c1e0520d843600d2905c6fb0e9948264098803919a200a903c5c1108a48164608868a4071cb43a647fb8ff60f043b48816a403232c46687f6a3ff0ca48dfc735237e1fea388c6eb0e2147f618d82410675228e45186da908f22c442351fb9086214e4668852a3f307dc2f651f787060e141918288a3eb22c43fd51f38b3602a40fa81a6a3e308941728288a3df07cc05481a6a3db0e4c3a151eb85c20a228f4c72d0e921ae48f3c8cb119a22428f2c70d10d71704276c8af116221aa271c4e301a613b28f1c6fb07360cea8f0c01b006210728efc219042e0e1a8eec383070e024c10b82e30511476e29b852f02514766031810300f5150e1fe8542a3af025426383fd090d475608b813ea3a73a5474b843f1d11474645c87eea39f0e341c351cd819e034c2dd51cb8e021caa404c8b9101147261c88742a38f01a4382843aa38b018c080807ca387209c317c88f0f49189621d86250c5e1ba28e0c0d901be00d28dfc8b11185086e10c821b0dd146f63808724a3771c8c2b151b989a2039a8dbc593095d46d636e86e30a7d46ce37f872aa36307140fe51af820246b6031807aa3570404031846100f9081606680db040107fe10280cf03fd46a6031846900fd469e2e991a5898613aa8d1c31501c208028d0c06308c601fa8cfc107233b0f7418a519b85be1aba2a1c095098e11fa29ec5430dbe14f28ccc5e10bb21d0a8cbc5d10b921d0a8cac4c309d6033c2dd51938a7e14f43829190a31702541fb918aa3231304034844b07ea10ea8c7c1c90ba6130c2dd518d80c6041422e807ca317125425f847ea3131cd41df88bf118220528c3c59b072a1d0a8c2c59b0e85460e39884710d0615b48c0c73510a645fe46688bca2fb1cc434184710cf545ee398868b22f30a5c8bbc7350fd6226446251758d2245ce2c98742a2e31cc42388572a2df18fc8ae516d89b21384073516b8dd61bcc39686490c9a193c34991698e1e1d2c8b3c8ab22cb23344655163824e05ca8b0c6eb0cc6153c38944fd8dd61bdc38844fb89f613f401a515f8d120bf4360515d843a0b8412c515b8d0e12328acc2fd0d120a5a386c6eb0e19) (ReplayFast.packedGroup 6 0xbac35752dba5b61e5a9bdc025046d4de614580b6a6ef48fc9185375899e4dce1fa843aa6e30bfc44c536fa332080a9b6c4a9016d4dae0e89244a6d306dc08a928ca6cf207439a42bb899e039a15bc2bb0e7e0ada9b2c62f25194d8e3cf9256a6c31ddc03c535f8f3e053a9aec0ff094a02da9adc7e304f54d6604e878704f51f76045828d04161f729abc78326ab49a49465235a46a1e0a3e5c04104161f2c13d53538e6a4d4640e83c087f70fec9a7c3f90dd14d36038924124ad4d0638f836ca6530be453c531785d60ee2979c07125bf1dcc96dc79f25194b5e193833b10061fda968c7710e914a0645f927590de17023f8c2c704b603bc02082930fe149c608484e4a4c708241498230a4bb210445f52358eee01c2912c4f10a15482e275934109cd0d96384836686bb0d7437083648f1b019c3c647dd858a1f723f8c0870fe11d9e0438766a347017c91a516980be498a3a6c72d0e991a9616a86a48f9f03b43e7462580d21892466c08d25b51d6e030875a919306c492e48c7811a4b7a2d7c4bd0b5d231625a927091871cb494048c18e5a45a245dc64f23a522e608391a2916306c499448a980d24c5a0a7c1b1029d229e0d892d09147021c9794899859a49d2447c72d24492226396920a80eb016c03a407180b601c203bc05b00ed01ce02d807280f3016c03c467b8e5e19ea33ec72f0cf919e639786788cef1cbc33b45718e6215c22b6c7310ad905860448160848b017c12240a1810e0282051c087014509ee045827a82c702240b1416581120592214c0610851109e0308426813b021c04e4475811a11d2212c061084910b6030842c88570184215424b80be092a123c05f048d092602f824882a301740a8415380ba054a0a6c05d029911ce0468472813f021c04f432b8dde0caa194c6ef06510cb6377832c8a231bb4288450f8dda143a286c6ed0a190c9e377832684ff022c13f4477811a11da387c6eb0e1d1d2639687488ae71cc42b9456f8e6215ba389c6eb0e25142e376850a8e971cb43a5474f8e5a1d3a13ec08b04f9220e45888a290f322c443c482f916220ba402c8b11009220646088a6907b230441e47e791821f9a3dbc8c10f6d1d7e454875e90e322a4440479b91521e6a41ac8b925ad1d6645c8758903f22e441a481d903e2072400c81f10011fb640f87ec8f7f207c3df486f90e221ba42dc87110b5212e438884a908321c4420483390e220ca3dec8710f7903de44c80f690f722644444875913221ea41fc899107d20c644c88308ec723343b14865919a220a431c8cd10e9204640888648f9b218c3e64861911e2182428c88f10a11f1e44787c68ebb22ec3ae47c991761f2239ac8c90e6922fe4638734914f22fc39a48a5918a1cd244fc8c30e691b6e45386da8f2b229436d4763913e1b6a07bc79501ed00563b180148ebf1d7c00a475d8eba00523acc759002948c602f9230a4af045402e9256a68f06bc9a352a580ce4a9290ec701243947c604991f0a3d7024c8f551a78212469a23fc09508fd02ee04780ba816f023c05b516f80ce45ba128c06704a1120604a8480890b0254242425980ce096212ac06704a9094e033825284af019c12b428981260a2221dc06908750576032815c816b023c05a40b3811e02ca05cc08f017101fe031807ea2c702448b14173812205ca936c10524d946ae02591aaa2bb019c8ae534b85d64a4a3eec7dd04f54d260e2924580ca49129a3c089022605dc0b05345894a139a9a1c7fd0fd722643f5528381e64a0a9a0c4a923314cfe3468742834701940e2815c8343068c3a081a0a67b1a4415c533b8aba46f23e5c7cb0fc14ce616480f5077a0c1a99bc755072245d299ac0d10d5d4c360dc805f26194cce011803108754cc6934880aa65f16ec996c4ff0b09203e431880e8f5722e43d5532b810e03bc149804101391f2e45487cb04614ca6088814ca64f0afc07e8314a64b02440e79314a647019c0e2834d02b91e3e0e280e6819303243c7888f10c216aa8ecc04923b14c8617286b0a63f018c024807e8ad715ac8bf530d822a4c3298ec65323d101f6031807ca6371e3c0645247808a018c9235319809246ba03ec55900f94c5e08584c101cd4c5608592dd8986039a03dc025003a01ea3b3c7670141020e02580828f470b7c18a478d80b6032402d878d11521e8c96e814ca5ef132c97b5313877a079a988c1bd0fad4c3e045928aa61b0cd40a6530b90421dca44ec89d103e20741e253098912139a95bd2b703d54b7e1f792dea4c7498c0645231859a48c2983c10b26054c164118837917620da981c09305b2039a241c09509051e2602d80c90f1222e43b98075000a48d2980c3dd03f5209606487890f1a22e44548773104a01cc0038424890f025424352ff80ce0b6c07352fd81a64bee0728310a5f3134497bc2e90d591f5e19a87d6a5eb0cd4945527381921e34454882524e54bce01c80a0a5e3034c18a52ef8eee1f8296dc0f309664b6a975d2eb01914bb617286aca5d71e343bb8074a5d3177427547938f2603222d7c7470b5d4b9e3a383a8a5cb0a2c18852e38a32158a0a7c05b029d4b8606780e106214b7e33a8476a5bb0cbc12852db84da110c3b0c05b0ec14b663b2842aa5af1e240645235a46a091a450c8c111421b6a96ac05b04ba00f403852d381c6038435647f38eee)) (q (ReplayFast.packedGroup 6 0x4a84a9255278aa617b2a92c65f0e1d548e2ca81f7034d5486375943f8a9622fc44f884b287d547e238856caa3b13c42865513812a02442c59512aa37239447a813312195466286951786525456400884ca78b023c014801901224f140d0551389f21612a88c019005608da805c315056d188e31186e89e8722943b586b8912f225c4524ed5811e024c0488ed5201605f47a1550f857a543606b80cb0629542e2fc86e8aa13509c33c5507914a1dac35e54ef900253baa82c8b509f9540e27584aeaa0316842b754ff812a024499654fd805203540ae54fb8e021ca276dc17d02ee3b6aa7cc0d701960c42a7bc76b1149510ea21889ea9eb51a428554f38e622202a78c74107d553be45b870ea9db0b8410e8252a9d749040a654e985b65392910c72d0d0a1a7c91042238446089437454e78dd208941c354e5842a094a982d471072a02d223bc4b307de10b498284768eb3017c1048758a77f0fd49df54e3820e0f7418654e1896e0fbc30e842ca9bf187421554dd8902121c2c69434a9b7023425a8834a9b309b485d54d785a6070493d54d581de03d46ed54d3809a03f415080b6a9a31be43a554cf820e071c07354cd87ba0c3aa65c1070392039aa64c2d90621531e26084e69197232c45554c589e215baa61c42f006952ce03294b2a96b52d41b854c1a54213f2a5fc2fd231152f6a0b8678a9771aeca5cc76b116552d638081c7296952de1f784b308824fce9f98424a96b080c2ad875106d61ca2a59c0690a7952c608480fb1d695016a02842a8f0f0a3c3c354af80a605123c3c09d0f0e09e2a56c86f117d4ec60758039275a174c2728175276152ae04982e301cd52a608881151d41529e02884ad0d1e02daa52c75d0ee9492602e9248a5df4bbc13c54a3841e09e2a50c11102f61ebe0db93550f5e0582a4fc05700695276105829104f1526e2ff87070dd15266162820b051a09eaa4bc4bb0c2a109aa3dc4c728f549960d8926502a5525633c9493872e09cc1c0549190b6235442c887b0d2e19dc3658748862f154c2ac841c861f0c5c068830ea91f47d440b548d87560c741c0548b8b3602c40d55487a90e0faaa44c6990caa1aeaa43d3a10bd905263a987428287052400d8142a90b1a5c3a554838cda4ceaa40c2e3077151fe37688a4a8fb03fc274547b87fa10ea0c1c7bf030551e63478742a8ef1bbc4525475a89e1242a39c8a50ed61b02a38c0ff016d51be028849f07ee1072a36c7250dba183aa35c31b10020c9aa34c84b117d519e2d085c2a8cb162c27c851ca52b13dc94a54538d02514aa31c687113d50663439418a8c305b40d4545f8e121512a2ec70906c1516e2cf8748867b0c6c1cd833ca8b3229443d867ca8af1b8c307805707f21072a2ac4f70a39514e34b867aa8a307dc1f3544b8b1e512aa27c8651075513643485c0a89705b42c054498bfa00d2a23c5a10ae1511642588b50e21510e423850ca88322b4388543f915e14343668710a87b1a1c24753e58bfa4f92a1dc54b0a1a04ac0d581d90b8d50e627c857ea86f05b4a1ac4ff0b0150ce046808b0d0219eaa18c38d0e8550be2a985e6a85b07d40f780e6a8570bf414c54298266060aa13c87b114950961cb83c0a8471cd43648710a8434a84386541f90a6504aa0ec83f10b1506e10b8288a8330234043848ea82f22bc4435415a5421c420c0c089010e078c0c0541389e215caa08c83f0f75503e02f882924f248f493d800b048d503604684b71069502e00d8236a3df166c8f7839301ce023c0d347958c4221d43ca539d83ce4e7404e540980a202d2812c3f7090d3ee67dc81b728113ee6a058fb9037e4092a05c1bd037207047df53ad82124eb2a04c1bb03723fc2a03c427280b4c2c03a54038392042496e540180ba23148e1814ca7ff00fc02e80ed27f622c49fec79f0efd4fee0be809ca7f30b241de83a2a7ef0b241de8791101e0e8a9fac59503554fce9858072a7e33c9c30e8f16a7df131435553ed823e068a2bdc57b22c54fae06985eb81a21ab22f2c5eb0e7217929f4c2dd0621468602591a0a7cf072c0ae53e58bf600d29f1c1bd066a05329f0c4ff0b1216c42bf53df8622039427353dd838a0f4410153db8e8e1af2233c46701054f660858310a7af18d431d86e8a7ab0ac43a153d38b321d0a1ffc40107fe1ba291fd23f048d4c3619a930d0f4a09129e8c5dd09c54f3e16e83cb27814f361fd841ca79306749e493cb87c60f6c3a153c98336466418a831701ca02c427453c7898210ea9e2c1450b32069a9b6c2b326d94c060839300a787082496a923f04894f060858314a77f113c21d53bd805e04fa9ddc3d70e854c060e29300a773074c0ae53b7803646b2927c79f249d4e961dc838f27494ed616f830ca7670b7c188478f80ca1e3a9d8c489013d4ebe2b28164a75b174c10053ab85661d0a9d4c7c904614e9e1dc93a5863a0e1a9d1c3af01cd4e8616e81d5262946e60ea91b8a6970744032934aa73f07a404f939d8f021f0a9cdc4d126f94e661978248a3730bac8dc5397807201c29acc0f502fa00fc9ac51a9820a46a29cac46301014d661479358a7271dcc3cf9368a7234a343d2824aa71f4a349c6c62f00294e2e26084e4a41703ec9055389879e0dca9afd35f0ee54e1e197836ca70b0fd420e5383906a493a9c0c5cb09d54dfe8ef8236a6fb) (q (ReplayFast.packedGroup 6 0x84c10887628667187416a927b24f210b400883f307e24a2c19c83330e1a1d8c4554a1d8ba63802325c0630b7a192c50e9637ac3e3802b1ac82724f218bc93d8009251928762de864b087a037c066806900c628742758e88ac670e4c09f5631924a1c4490b87130de2246c32795bc943b192c21e80df019a13ac50e562f8bf2183a3e7c0410f9d39be37186dd0a81396e7378e5aac5b1c4c2248833906622d250ec8f901be037403380631cae58b474a854f2c62287430e86af1d3158b621e962ea5c70374066868f0621269e2be85ba8c9710f447c864b25c6269ab11c39306e528be18e9586934f588c32789a70882588451755e585a61f5a517c9a70882588c21e88f901be033403384eb2192182c84e825d12c1269e47c96332c5a153c2a48a1d13d257c44c68a2f0de21c244d3952f2bca1fdab16c43d2c5958ce21e88f92c5a58c62a7854913d21c14af8562d81be03340349630ac47192c21e80df019a01a4b11962d088a58bcb18c4eb227558be47c92e2ac5b10f406f80cd00d213ac89e56238882110c325843d11f2037c06692e309d6452a325c43d01be0334b11864b088658ae2758fa6ac531fe4196464b887a037c06680692c51191e32586dd0c8d588e21e80df019a01a4b11962989d63e62b13c59728a9588e21e84412b6e588ab12c0db019a080ab11c0671eea193c47c860b1ed209744b0962190d61c4a888d111088a110488a5111a222110c893561f887a56daae2d5c32b8958760cf80b2a01b021c01c809f0f061dfc3bb9269106a01c411f814c9daf3b5c806817b1dc53b5e0be81771dad586e3048742a7ab12ac9ea56198de61d22b0bc25d11cd0ac6158830cac2b0cd41699264ac271d942165611879a080ab07c3ef08e5492e0db924aac1b036c011918502e50f1e06e80db078e0ee246dc059066a0b4c46d9264ac1722b43fc83269c47376c6f88dd502f237ba6edd60b1bb605ec711560b82fa05dc6ec540780260014a035609ac1257aaae9c38f2ba558262ae88feac0f1574af556058ee6208421256038e060da4aa956018e021c9aaffc301078957f6034806700c6394cafdd06f04ce429aafcc06700c6395c8388267215157de1808998abeb096c12e8e6ca4eb49d444d55ed81be036c03480652bd957ce38095f0abdf037c06695eeabe301a403284f70a81256630e825b12b157be33684eaabdb150427f85baa1ff4f0487f55cf91ce573c47b48f991f257aea5980df01b601a403285bb0e0213fc2a055e98ea653eaaf3c023002e0512aefc0db019a5776101839303f923e647c8547122a24acaebc6f92bcd23e647c8667123523e6aeb95df11f21c04aa948f991ee2454495854711f20e6caee8888abbf019c0328703063a0d8aaebc9151256151c38d95df11ee575cade891b0df2577490155dfabbe24aaaf3c5c110ce57968b295e38d321d22aefc6fb2bbe5786aee8748abbf01a403386930c961a6448d55dda4ea2352aebc06700ca575aaedc3bf2bb3207446b4e6f84b639baaebc3972bab0c741b3548b872a522aae9c58f02da0692ae8c6191be9573e120891aab9b03740668314ab970e2c1f455c98b1e1d0aae3cf891bee09947b755c580ce018c72890a504ce41b2ae1c26104ba4202ae0c013085956fe13088e6ab7b01a403395bb8bf21922adcc26121cd56de06f80cd09d556d68d6801d04a14fe60d993f8ab6749040a955b1858e468a3adc75b048d56be37186e7044d56b61c68382ab570824acac2d5048d01160229594a467012c91955a9a38210eaad3c4cf0875569631994e4ab47038c0698202ab43034c99a559f822605ec0b147e3a43609423d9c28f0f660584001800f0f0d1ece3d987b10fc61e1413c8005013946161c79184ab3b15a40b252e783820b5c9734787858a1e1aacdc3cd07b20e02202c501080a1ba2accc2cd0495565e0de814cab2b03e403f5371811a19d4107959526e2468aacac2f904f61f7c181878aab2721ec42c548d87165232ac8c8e1121204cc479558f80ce094c01580e6ab1b0e2c3a1558b8dea1c32ac4c68b0919561e27b95858e121ba28e4c7552391560e0238080ab031b343679518aaff16542f4557d89fe15fca3d8544aaf7071ca5555778d021684abb86d50d9a19dcabcd23b0e9155de2d08681292255aaabac6f30e1955ce39f873d034e069402680b6aae31a2c04d956f914a20fc249556d8e1214eaab5c5a10ad955a692e915aaacf1a542f88676aacb0e5434880b10579558e2038413006955861cd83c08177014405d555fa14642cc33a90bcaabb090485d555b943e19544b255598ea64ceaaabc5f9086a1922aa7c6ef2a9d555637f95538ea61c9aaa8c68f057d553e44f91f5064d48fe91f80749fbf3f7c852833521c955362a79414aa971bf42f8917eaa930a4c77e5547812a02442c78582aa8b00ac12845c3a95a170aaa1c55b29f5550626d85ecaa7f04ac28746db8db6212c285553d811e00a400c80912a7705140d4553990de171aa9bc59b095d54d60bc85c6aa671034275552182565482a98c08f01261a3c15e552f86360ca2a91c393011e0244a91552b845e0c6ca958326a52b164494a552d9ea205e4752418383061cd2a95c801116e5492a94c6f71eab1baca944ee1915e549276ac0931daa3b840bc817b1ea93b8676a808f01263aa40bb8ee0aa53) (ReplayFast.packedGroup 6 0x3e747c08f851f17023402c88dc9e9710f4adb84891e6e3e149718f4b1f0357347bcc3df27753d2e28b91ba9e6f03ac01c80671eea016413087671e951f3e06f80cd2c551e4e03180df019a1f3a2d6c087011a375424f8dfe8427018c0338df50412084c0328ded037e016493d87930fa620442d68f372346092c12d83351bee3d146fd4f3781be037403186110d321abc704490380d2240c79b8f989e8b0f2cae64f379f363b9a30fc6990c3d380e03480650dc61b742a249039c0a3b9c0cc843d2c3e3e6c2eb80691ed6176c3a185dd019a009c00b8f591c064c1420e8eb10abe240cb1188e101360e344764f2381b6008c77dc38f02e5380e03180691bfa019479b81bf00ce3dcc02c8489092a12947cb8eb1011a12d44198f4700c601a46fe80f100ca3cdc0338f7301ba033402c838b071a0dd41898f931f020cd49fb483381e2380a223c833088d3bbe400832c9c0b381477d95e69c0b3bbc21e8027002e3bec20e84951dce066406f80cd1f1613ac2ee93e11c0a243c2b48f449df73bbc21e8ee70a323bea783c5dd2b6d3bee06f80cd252a13aa777cee71f363e323b6c76d0a15380e08a8e029dcf0664766c59f2965250e3879213065123760798261058e228e41a92490ee6000c03843338666223a2f0c7550e860f642f345cd80d258fc28dd10f0882447a1e3c06900c6474c19cc4410886452a0ccc43d01ba0ce42e68f7911ba178489d84410a3606641e3911f233e17b21e3c43d0a36178406e80cd0046005c7b58743114658cc189419991ba44ec19c85cd1ef2178493083c7033217b2325c20f23450f1e19c85cd1ef2237489d844124c20664221806900ce0194325911120ce4344802910101e206c44538261058e1f5c19783c72269192e19c85cd1ef2237489d844124c2019c032864b1fca3f7430582611faa228cb0e8ecd0526250a451c023002e58f2325c3391ef2237489d84410332192c03388a32156412430580f10362422c01e825d04124b543b987750ef24a443e487c703d244cc03390ab2c3a3c1c0bc901f06ee4364166949c91470ce47bc88dd227611040cc864b00ce03cc451903f0c1606c4839803d04ce01c43bc87c703d207ac1de90bf071a0dd4b0e901702f23bea451c8dd227611047bc96170912125477784a505163b9c451808d1e453bbe46e826106723bbcb1d906eac2f10f487f4eef84c2250a773c2c704c21104244849511463b9c791860b0966232477748a384c203cc01c88a2a4c31784930843d270f3dac3a152618882110cb0d914aa2773de446e80692276287479d860b2c2e426a91ac20922670a2c1185113859a498287fc0df019a139a7b5c0df019a3daa87bc25d278541be17e894ea0cb4164079806900ce41bc77a803d0526228e91a88a2a0b30bb413095fc8bc3037403487550bc2400c82c85d1278243da82cc0692b9a43ca801c75501ba110471a85d12b9a43ea71ad0ff2291178621e80df019a019c032805901e638d4221844120b2098486291492006455430585e109ce427c8328489094a00f40d887671e5943163aa80dd01b601942ea85d120c23ff4453832f066a0ee48995059a19e17448644e3580d2019c82c8e35218a174479d5059a22617448874e35858e098482c80f30ea21d5403496431c6a4e1c4535643888a4c443a889672c8a258282cc06900ca3fdc2e88ff29c6b45042ea905891bb3de42e6833900d2018c89d8e8900d2018c45d94b3087a019c0328e571c363a5c3058e452c861d543a885d52b9a38d4735825b12ce258407a80590de64a6c45591650e92480c25d83bd11ba5852b22c8cb2535590e28d85ed2c3606660118017033204fa28dc027002e146cb20c593083958fe0318e78a27710f406f80cd2276139a3b3c2c704120a4c3b3561d819a005cb0e47678ece028421187830fa6091ab1ec395027d58ee01180172c6558e61eb93c0ab63096cad856378b6205ca89dc339094617347bc94b30046005c8cb838f082a051a84ed4ef2a5d403634091be9f63037406683109f5705b47d2c31d07053de619c8f790b993e7e01380170d1a10727cdc5192bcd3de62a995e69ed71a342734f5f84ba42424abc95721393d7636783289e9b0cd48964f3b80d2019c8604a1da276111489e45cd8c96245219cc33900d23e6403483391f3610f4b0f80690ba63d640138017252a16c420e8e05094a3d1c0d08a1d1d610ce621e80df019a0ce422184410b9a3eb47d393811f61173619c864b087a1734adb8f3b1e97182c7b44f3b80ce3dd44abc25d12ad173621e833908821732702c0df01b603340118173071e4d149fa4e0382f240322e6c06700ca016401380170b9a3eac7d28f791e7617742ed83170c1618247af84951ed603c496a88d927c23e7c01e82090eea58341f78f4d022a1d722e6d29500ce019401380170b62380c79c8f751f46182c304841d0b9e17347b4960d1eb63d24078811526be4b52701c027002e17442e585d31eba182420e84a52c1a3adc0d08f4b143b05e4470433980c6381432583388f9f13ac700433980c637e419c843f1c02381c109891500c610f402c8027002e16c494a8a1d0ba2462c3058609083a37c46ff8df309121294b06808d096637543e78dee8673018c70183390b96380219cc0632c6d084e03180671bea037406682d3058e37ec9608df68423)))) (q (q (ReplayFast.packedGroup 6 0x1f860348ee301d601947e4811100ce40ec01d80dd019a3b5c7739055037a0b4c19a93e30fae1e9c12e880f20660e8c1dd830d05160a7c3f090429dcf0374066806907960df482192c70fc3019c034903b041e0b3407582790fc21ddc03892d504ca40cc305905a9d1b0654158806900ce56fc81d42b185623b9c0ca819900d2019c03290c11fe643cc0888e8c9e27142409c4ee79dce0ac40ca819900d2019c032910f21823fcc08895cd07760f2c7a692b89deb04449af4ee7856206540cc80f1019a01a40338065002e05d40be817721823fcc78c9027036202cc1458ee724fe0a8484d90e325aa082416692ee9dcf01940348ff300ce430487985c9250609843eb8773225a4a441be94a321c53a369af92829d17145c20e45c980d20b1c16982cd21e20df486b43a9a5060b1c9174193819a005c0c98f32856301a403282b1036206bc0d98fbb1fde0dd415881b100ca01a40da8ff7033204ac21e961f232e17241d48ee703562382158c43d01be033415884ea9d1349a408888b1047a1d7a740d2bd2505389e82c80692bfa1e5e12e908485630ac471387969c6704449aa4e27887a231606f80cd26891e5e0cc812b0f2e4fd41d488e08f2f06540cc80f100761f143bb87c30f0210f406f80cd0f2e2314984809e9c2f005c9bd48c58e821cfc03480dd00ce3c2c77a9283118a3c123cbc0dd019a01a4033817d1dea4a0c1c5838d0f2d0ac62de8195033203c406e80cd00d207a40f5817d07760ac476b83a9071a0dd478983bd0f2f0c3478243a981b605d4011806903320ac476b81730b1210f47b591970e86176ca5942b182ea033400b84a5016906560348063033210f406e80cd00ca39d470b8111032a3a2c1d48e3303624a3493487c50f2e3a242eb8e2701da03d46f38e671e5e3b9c7bc82b09c4f175c2de806300d2019470b81b103d23cd40be8f2f1bcd1e5e0318069087a1e5a3cdc17d0f3527a6045820f0eb91e6e076809e875301a4031843d07521e5eadb8e88875301a403181951d16177479b4195887a036c0668027002e151c0ca85090a9210743cd87970752164c0fe479780c601a4032854701b6008c7a589151c4e58dc29e43a99f3e0ea43a183e1040a1754a5943a980c601a40328e170222019c72980df01ba3cf494687a10f4e1f7c407923d0f2e389c1ba83771d02398c16983350752083c13f824b0d3e18443588e908f2f018c03480651c2e009c00b841d29421e5c6f3479b887a06542848027002e01a4031841d09123e7c2a6854900ca385c088812b01ba05d42cd879b1bce00fc74689e91c4e06a40db8395251a1e843c0809f01de3e0a746c06300d2379c0958e33035603b479a49e98a8e062c3a18ecd00d2018c74685d52bd6283a3cdc43d004e005c20e806900c61e5e2528e88832b018c03485470256036c01189e90f2e379c3cd8e2702e60654a2a89088f37018c034812b13d21e5c6f38547019a005c3cd80b501663d2c7c5869100d2019429e838d0e860f842ea82049f1701a403184a71d113d2e03180691c6605dc470479b8a8e04ac484859928a91e5e031806900ca385c08887971c4e06dc96d8f4a8f2f00fc031806900ca385c08880671ca6037406d802302e605d409c87970f361e7c3c193e3251a3a0405e81b106fa02747198e6305160a3c7c1d4e31ccd27a62a3806900ca519429e859f0b6223e44f1c9e30a9e27a27a5c03f02f604e279ec06300d2019470b81bd036e3a041ba8e269e73009c00b85912c813cde03180691d113cd6031806900ca385c0d8811100ce394c79a81e90f8a1f0c93487ad27c63a041ba93471c4d3cd6034806302fa379c066801702ea3cce1c680b29e6305f49cf4f2f8bb61d0c773c0df019a12a42734e0980d2019c38286489c0b01940318e1a9bff52e435c4ded887a01940318e1b1207175c2ed938691b70cbc0a948c59ef24f02419c335114d1e4e382854486670a4c050421380b203c446c892511b60ccc49541999dce10f406f80cd004e005c4818213083a14640cc879308861d9c7d3479380c610f40138017083a146406f80cd1c021d9e18b84e48333005c21e802704263b9c7028723083a144c0cc859f00d201942a2870906dd084e7738023002e48a410945ad80ca018c0da81bf1c19084e2448199120612e4702843d1dce019c02c87930b261d9c0df82130b5a110c7d38f7b1ed6125425285dd0bb63e8475d8f610e86023407588332c2a3d3c1ba8f948b5b06fc25c80df01ba019c03180591c0237d42d68e07092a12942ee86191bfe37546f888c501da49e493d82d50d5a3822109c19912063b9c70287930b7a12e40318ded1c0216b425285dd1baa37c407682130c1637ca6f6cee71c0a066448187930ece06fc2c984b900ce1f3c6f68f2f094a127c7ba8f851f163e72797c06700b23ad47538eab092a3acc04688dc9bdb12242c98767037e1c8c3e78ded092a03ac04381bf097210f4337860b0c223cbc033805911ba3d8c13388e69e5f019c02c8f6f1f063d94462930b25a937b679b8f848f9f4b8c7c047678b26122421e80dd00ca3ce47b584a50bba176c74f8f2f0e8606d43b396391e691d9e03280631bda03ac01c84431e7a019c799805904c21d9c3058f308f27066448184b91c0a10f4773806700ca1e4c22187cf2b6e3ce47ba81bf1e963ad4255849f095a) (q (ReplayFast.packedGroup 6 0x1643ce88d91d9a174494a85b1121224ac48786ed09e21cb4285884310a615b42b784b307de06dc94687a10f521eb43ae882b085a1be41089347207d174621e80a1033204ac78d88c51ed63ce42f085d08f3b3cbc1e345d1832a110c0cc803b088203740339155219e3cb48a38e35010e0fbc94187730eb2182c84f43c79d9a0f1c47c8924878f10f406f80cd09d605540ca8443088201a403283c70a7a167cb1080672192182c4ab4155833204ac0aa85d10ecf10f406f80db00d2019401380170a7a1d9c20e94650b7517460ca85d1078e028421e8f390f3a24943a885ed00ce018c72b80df01ba182c7228667233e1abc73589591d311e760aa81990256153494a89088ba306640aa812b0ba23cbc21e80df019a13943b3c06900ca14f4b13859f11f2278c2a4854d141d1746095843d00d2019429e859f0ece174494a85b1004e005c4628f6b093a583420e4767922a23e42a78924893b04ac0318ddb034223820aac199032a04ac21e806302aa12cc74a8f1b1d2505560318199093a236471b80671cb202840aa83351d061d9c0318e948ecf06c403380631cb204449e78e6d058e173607a924882ab23640d88063022210f402c85cd02aa03b474a88c51bd5173603380631cb20b1c1698e6d1e8a3a0a24ec0631e663a52121c3c50b8e21bc40d423f8dce0d9a050c063014239e421e80df019a13acb0b84890332018c050843d118a379401f80651c2a044411f8e3103624d5c3cd423f8bba3cba050c0a100de239a11ec0cd002e02dc771828b0f3a1f34118419b804e005c2558e8a8143065422180670142066c85a912325aa1e0a11dc5d72391066e0cc803b014201c421e819b040a182cae242059ed6037c06e80cd2782139c2758311094247220cdc43d032a110c06f80cd00d2009c00b91110336447424a87668337065422180a10332019c85d928321da4b5484a80651fda04440349111007601c421e8059011a12cc1f7819b0f423c1c82988b103623a2411f927a833701947f680672176037406680590eba27a411e823b21be055414f81b1037a0c3482983d1221502860ca8443033200ec21e80df01ba0334034806700ca016401287750f02081488890bb1fda448c0cd85dd022213942448495094a447478883ef014227a4145828921bd08163b9879f0eea066403380650336090c2e68fe7216a04449f191091c4e08142e782b1224108160cc80651fce04442e6843d0f321e0401d8027002e127420e85090a2e18241028138893b122424e849b093e3c3404f820582ea0814762c3d52b19389e0cc819500ca3f9c0888067216a1dcc01d9119011a0fbc3ac87838c164242121cf3503371dcc3cf8775033200ec0ca8441025610f4033806500b223643c18243209e3fa485b8f1b116206c4088911b09660fbc0cd4783833201943b9879f209a3f9c2e4c1b10a370444946419b83361d72121c43d01be03347b584eb0ef21f1c0cc80650b7a176c2eb85cb0e86090c7e28feb036a07a40be81771d8a064c7db424383321dcc3cf811104864144158c1bf2519090e77a81988337090c41a4195832a01a40cd82b1087a3c1c8874195832a01a40cd82b1087a146c79795b683370ac40ca8199025610f406f80cd00d2009c00b87e11e7a066c87a844521e643e478e80691f163c140758067214e12242e4877525aa182c84245c981d601a40328fe100ce429c01d8781013e0284305817b1c4e421480d82910b92435c9e1837d066a43c20cdcf3d087a0ac40cc8195007601a4066801701e63b1c0888ee70f063e2c79d8261058e4a0c3ba87990f92182c84d820927860cbc77184ab095a08c414580b303361d0c1f093409dc703340138017016a10740ba8f128f0701a421e80df019a005c3c18a1d1dc6139498291989dcf3b1c08880f3025610f406f80db019a01a403380591e2e287478c8f1b1dce11148639139058e4a0c3b987750f3e1e049f19131079a4ec47c991429dcf03cc06f80db019a01a4033805921863b9c89b82c725060f343b987750f024ec47c991409e37009c00b84952316519420e4f199e3e111478d4f179d8e1f8401d843d00d23c5c79d826125061dd43e4860b2136498c78c4f178256037c0668027002e3c5c78ec4e5252a107278bcf170c16389a78bc495091203cc01d80710ee61dd43cf87810c1641941638f1d234e3c5a78ec069013e02840bd8333051e3d2c809837d20f93c5e03480591e3a3c5c7c9c1bf29b53b1e079803b00d210f403380651fb23fd413084451fe601c47fc87750f023e2c76390ff09120284149860b1fa13e2e06f80cd002e482c25293049f070a4c04e4f4d837e05327a5c06900ca3f4484c811127c53cf60ca82b1087a01a478387e100ce4304adf90f287b31d0c1ec838f03f53cde17e83c49e6b10f47838f33ac3e3cbe2e994b29dcf03cc034806700ca3fd4861912f04c20b1c9884ee3887a01a47b58a1c9d1b0aac70b47e187ba57323c1c4a51439129e0cd8742856306540cc80690562412c74690450f063ec415984a7019a005c05a8069087a037c7c0859509ca415a253cfb1056601a47c084a720ad1e0e03480651f920444033903b007610f401380171dc603ac3f08ee70f06027404f828b0912385c81992d50eea1e6409c850908393b9e03480651f920444033903b24d24f8c82a93cf20ad) (ReplayFast.packedGroup 6 0x18c0aa80a1032a10f4109819300b2066c7068f071c35066e032843d01be033401380170886066c2728fcb200210741f083d8833710f406f80cd09d608c40cd80651f9612b41f087428463036c06680650b3612840fe8fca833710f406f80cd09d6110c03280db019a019c7ed8fcb20023b2c305962503fa1f3c7e983bb02ea1fc47f14059842601940aa80a1032a066421e8067047a00ec2218231091201640cd95b71fb63b2c3e7879b1d023f8a0cdc73d0e721634b0684a10912019c0328fdb20023b2c7de849b0c16021c3cd81131ff61f847e94059846210f40cd843d01be0334275848901e2019406f80db00ce01647ed84ad093e3e047fd8fe3011a12cc1f782c725061dcc40f883508e606d42b285bb1ffd08c621e80f1088600ec03280df019a019c013801709ca3f6c800841d0a2e182c3e78fd31fc6097410492d50eea1e043e4823b04624de476543178b3606aa11ec06302aa0194109961f1c35064e05082132bbe01940318155032a066421e80df019a064c7068e1b09ca231424484951bae386401f817d09660fbc3cd877f0f56207c23985651e46382c08981af02c1064eaef87410e7e0194033803b0886587c8008fdb0c163f4c12e8fcb01e24b543b987750f02064c7c08fe28327494c03280671fb608241638247084208ec76581931f7a02240898758847705f47c1421382aa06540cc843d042608f448185cb0bba019411d8317035e06cc0da8fbf06ea3fc218bc0651f9a06ec0e08fb506ea3f1a11dc03b0b961774032843d00ce016418b8fc11f9a231411d84b91d7e3f0c04380eb07530984163925a86ef1dcc03843178b9610f40788377062e01940338059118a12547608ecf1d9208ec25c808d07523b0a1bbc0f1007616f47988489062f009c00b8316847b084c032806302aa10f411e85d7118a0ddc6eb806500c6055410981950bba172c70f85ad097238340cc843d007e03b40be806300ca019c70880590476384c163878b0f023e0c04e8e0f0516385a11ec73f1bd9084e0aa8e05087a3ce40aa80650142084c3e78fe28427055403280672b7e3f6a0aac1550a8e0284109864f0e462494b1681550142084c3918547087a01a4032823d122a158cb188513116a21bc2e0836f0b3e517a11ec5bd047a03c40cc81550142084c39181b102224a3493487c503d60eec1b9423d82aa028410987230c9e151c0348067047a0f1c492860b0bf21c1432688e70e261a4c45988310ed6112435f826104ce40ba1e3c0a102aa084c21e8f070c16108c32780dd11ce467c1e3856d2bf1108e21e80a1042605543058f070e46193c2a380dd00ce018c2248e571c8a20c4459919f0e2639ac12d896087b3145cb0d423d887a02840aa823d04261c8c3278547033204ac06d80cd124a246c37a870d116a21bc2118f39252a177c7cf83d8847b055405082130e46193c2a38195033204ac21e8027002e249448d86f50e1a22b445988b5108a20c4437844908463ce494a8317047a242424a93e1244a243a211c5470b8e2452109c1550846155c050815508461c6c109854700d20194484855b122a23e42cf854509de142c42288690b8d108e46c8213087a05542a38199022206540138017124a1bac2e8841d0ac6376438888b3115620c4495872d0bc256f448d84210846195c224803b0ace06fc0de96448acf16f40338059251a1e843d488110eba173c78384950b964104834905f0422159c2d545cf80d2019c03290cb20c608442e784ef0a891786492843d0ba205542b18f9f1e72084c382891b141e195c2eb87430bbe418a2e8c21302aa151c4f489152c621276a9c88b48427055421e85d10b7a12742b184150ba205542a3849d2c6222d443788b31062249437585bd087a158c28981b1032a037c066806900ce019427285c10b3e12e470185451c121c2448d892b0cae1cb42248213219512762e885bd0332076421e8155014201a40328027002e1c6c39088f90b3e155c2a2841d1f3e13fcb068a0f0e8612840cd85e10939283e0cc838f2b2117460aa89150ab6066448a81b102aa151c0888195124a27a4484928d0f5220446ec8a0f0e2212e42e885aa9bb31bc437a95bd1235283e0aa8199124a23640d885470222065403480670e2222cc455883122ca24ac90187490d2612ec16b86472492246c0788615089127a64ab819893c70824ad849598b364cfa1f0c3e12c49255e09592948fc31dfc1f787588f9b52b42e345db8afa05ca2ebc5d70bb517360d885cc8bb7176c3a143778112021c04580630f9a37641bb8de08f9b022404680cd00c6005c0c99305093238a23cec17d01da4e7211dc0df01ba03349e092e309d608ec188423d887a110c01d811100ce40f4831823d1dca182c3ce9034847b08f43059034847b019c81e803b00b20974104823d095a127c7c0905d208e02341f794a525051e76104825d010e03ac96a87730f3e494c3ac928d0842030c12345e1832a110c0aa8199022210f428b819b029e009c00b841d091203c401d80670f4218bc3c087790f3601c477c8f2b04ba182c77645d189e21db22b6c25d21110f1e176806704c2432c30595f882ab10f41e3819502aa11042b68f3900ce43240508ecd229217442f685e10fc243ea2f0c0672b7e43222e8c19508824314801456d878e06640aa819500761104088812b00ce))) (q (ReplayFast.packedGroup 6 0x1a143418bc4a26b51ac39a513387160c741d58382941f026c50751318a9644be0998ffea25b01644cd511b8636433a888c1e326a544261cd9352a1ff0bb415c50f58a963ffa879c4bf0bc53ffeac08ffea1e3151cab650e389fe517a7fbc39b1fed436609988bf217e0ca442586d90a1d435e909870ca19f08a419350c59e36057ca1a50c38a0e05c42c050bf8ffe200442587350da2143a84fcf130a1d426e37794149f971a0c7e55099a8d21442848c31d293541f61fe84c7090141be025846a91af4d4446b506982e64e9a832ccb10736359a82fc381039a05ca82ec31b2c15416e2fc90598e0a1ba282bc1e3149541561c88148a0a3046409f504f80b227324d8c0591361263637586ef1319412e42a944ca093041403f50478062007c0a25045a8a62e74770cee1110d33c66788ce919e6410475f8ceaa0870e5c19d50338cc21ae2195c31b0655137626e80e6804f009c81950418ea21d0a81fc6e30c8540f628080349fdf3fbc641503b8df60e6c3a55035a82604ac0af81a8a067037c243502789e2166c7e2885710aa211c434943aa03f1c14326501b8e0214ea706ce0d0d8a1b1c33e95930ae5383645e8f3d10a63832112c225042e183a7f1cc691fc631ba80bc6511fca3e5e7cb88d09a53152c2a68d28a0271944ac550058dc61b7429d50038cba1c32800c1cb023e05ca7ffc7111e2f22b43fc88451e2d3fee2a395189ff304242754ff78ff654ba7fac72d1e953fce456870e9fe3368c6c5872d1fcd3f8e7f18c729fdf31ec75f8c909ebb220444f88ad23ea3d743874feb8cce17e47ed4fe9a8d2143a7f3d1811f893f863338fe09fcb1be4af14fe1ac063f827f1cebf18d53f8612886469fbb1c042ae853a9fb71bfc3214fd98d32341a7eac6991ae13f4e8fa832c9fa304cc5274fcd880600c43808545080a0c740ae4fcb8be23cf27e4c15d0a893f1e2d091509f8b13c4ab54fb782663eda7e1c035064a16b628186e886730ce42d64fc189e2504c8fd850a9f7f140c0ac945e9f7b04cc51e41298dc605640944fbb8a0604a27dbc1e32a5e523c1e24fb59b2233246cb8ecf17652db65b68c8718723b3c6464fb186160b027cfc31b2a950f0e9b383c29f3b1a546ba48cb91961c42447c697111d3e6ea29869710f6234c3a54f97915e4a6a7cac1330e6a3cf440086d706513e4e3968f309f171bac3768c709f071a64a684f6b8386039a7a5c881115a4a6a7a2c05d24c9291e0998a469e7b1cbca2c4f3b8e5a220445695749e731cb479ac6f31ea93cce2a4854b1a653cc6a298681284d3cbe18094729e5b1c043744f2b85b20c52791c7050cdd3c760998f1c9e3f505ca294f1d8a22545419649c580b2271278dc1e302fd3c6643d8e429e2f1434789c6d90651060e376813303053c3639686f328293c1e95087129e0b55d427e8c3c9df315242a58c569deb1cb43978c8e9dcf078c3e647b385921eca11dc0f50475187e37c861e9dc70404041478781de1e1a767c6592ab93b3602f94d69d9703c40f44ec9837e5002763c2d326193b0e162935891db1b944764ec1820e4f72199c04106653afe34b95769d3306ecace4e938d025242745c4bb29bd3a2608594c69d070b74a6747af822a1eba740c03f27f539a61678278918f12cc46345af838216ba460c6eb1181382e2c78e0a943b162c50e48d9843e236211ec1cf0479176e0e785da8f3700fc3cd4e438d02559a71bc0f329a938d61cd88889c53075498b4e2781fe4c12710c58f286d387e08f93e69c3b07249d64e1b81fe4db2458c05d1161066e313819a9c33155caf94e178ea2550a2bdc1cf0af537ae6f58e11016d384e1fb84809c23007400f828901ca1202707c61d0eb5383636a85729c1705b42c14e0582da16046f6c6e7070d37ae06880d3051200cc24049e993d2390c130908693d3096c12e8e6892d727a44b54dd98e5a1cc450249e993d224826ebc68f12e534b60fb957e943b05b425649e98cfe28744f44b8d842a094250ec72f0dde02340438a0f914a20fc24749e98dde19fc046808b0d1a2764397942728a6277a4d3c31d06bd262e2af872892d7262c347896b05f2251a4c5c98b0d1e25ac33f808d010e022c14c87e510ca514c4ca496185b6095a412c825000200349f94903805e0e241c0921b071e13fc0b948ed87060e241c691f091b30d0c12a48c5842a095245dc6e50c91207e36094b90e25204637383628fe30f34a5a47e181fe02e23e7c28d26711f2626593208eb7501c3ad479789a207542dd4767841e56623acd11d225619d486f471b8d12302a354cd390d16301a353c6a71a621a5469a46a78d321a5c69645e18e0e17e432145d18ca2197c5c64339867222ea2e7c103062916b674b8339867228722b6c7a502a5159e10482d3048912b627c858088e71ba41fd84238c0200d2210c6f322ce1d221f0c3b907160e1a1ecc62b2b4d0f1e10e91ea86eb57ec1308796847b13244d34231823e48e2109c7050c85081635380e50d51066e36e86e324360b6c1294199a58a05920cac7c90fa1064e18d917e82ab24542a596091249028630e959480b3019402c806702aa06540cc80a108823f7421e8ffd040a56fc7f240a180ca018c095843d1c3a10fc70d8e211ed623141028dd71c261d9ca59806500c6174c8cb8e0d0c1605f470788e105260e54476405980ca) (q (ReplayFast.packedGroup 6 0x1cbc377846d1f7e359c6bd88a5113e22f443d88af10a6390c6ba85f90e0a411465d86f70e1e40fc3278a0ea08b11b418e86e9080a13bc5a2857319e2057c89987569f7f06146d78b2f0d0a0e3c377846d204e359434b8db51a2a103c1fb8b449b6b19746da4cf18d1a4612597c685071e1bbc2368d6f0d2e4264346859b208a05243858cf105fa2cbc659903b0736576a597c68d08da0e3c2cd870b029233c46b791d70e06009c6b4888d8bf2199c59740278e060c7417e868d0d2e009c8eb8685071e02542368e432476223444283970fda224c1c086bb1f7e1014139864f24ca456284cc6971abe1cbc04a846d090634ec07288a5117a21ec8b288530cee25c436a8397277645c2822cd6f1ada1a5c342838f0d1a166c3a18757208a32cc18d840f1a2e197494d88ad11661fe4442876b064e514c14686baa08b1bcca4682732089409e39788bd10a6229443d85a1288e55ac0af86d50d9a19f43a6827326f536d66ff929a9b5f28749fd4b37997a1a5ca2989710cee09cc1cb86d5070a057c2b94b2f9fd6283e97b86488fd33f4c3f449718d2e19dc365874a87871cb43988d8c862f45643f58819077d0c4e09581d90349061618983f7165e1bbc2368317180202ec2428481097e4fcc5079155030a30a46d78d5a830b11b43778c0122aa04cc396943f03090c5e18983f7165e0254236868d0936103c24a8419204e0f0c59b831721861a244b88b17006a04cc19185fd09fe1ba43809151184d2cde1e186ef08da2cdc861814721362d1c69a81330a9236d484c509ba13643162a48ac2a1371bbc396889f108e4a9c2884b37966e34d46c6904b8a923f9a59bc6ef0e5a431445e813310a63f1459d43c38dde302c38d8d79166e346439688bf110221bc449904b1aee528439686ef03c60bf41e193db0b89412e2a7865d1e75409e3778d6b183a366459f86890e5a43627f8ccd3177a15d61179140893f1bdc84d431387ee2cbc2368b45081e459c2ba8313062f1c6ca47868917e630542a485a120963f12189c3f7090e132c8eb868d230a127c207838f0dde11b478d83130ea63ccc7f883171b1a3f9e3989304862f409c79d865d1a450c4e1fb84870996034c07291d70d1a461424a840f08da1d5c1898feb1f8e0c5c7f38c289f8f342c67c8fd91f8d0c5e24f84950dde11b417e83170256431469a8d9f1b8643c63299472a18b1cb444f88bd108e214c2888fc50a92348a18bc38f0dde0c5c0ec90c51a6a15246e187cca18b1bbc3969035910220541e24f1b9af23464a4d92ad1ac515d659783f7168a1bbc6cc872d0ae92d1671084848aeb30743448d6b071e11b424d849f22ce35fc278889f117a211c42990350a1d061660086ef08da1cb444f88bf23ea21040c291550266528c95c95692a5e32aa0c2c6ef0e5a220444988bf10de21043de889f23ea41f42368b4502664d9c0f1952f1e3643140c2815f0e8215d4a528bdb21e254d2a52c6ef05fa026c1e18cab1f4b0e5c7d2536797ca4d9c67254a3984e4d9c6ac4b45962e2cac5a282fd0d7a1a4c34c8feb1681283e6008c0b1af234fc5078b36a94344ec677549da2622d1aa4dc72d0dde1dc46bb8feb288152463448c26a91f1a2461454698ca6457aa2cc69928930bf435e54419ac650846b85379a6f20692a1dc035064611ca8aacb33168e1cb4ab4501ba91a0eac8aa4b2f965e4fec27c86ef08da105483e8c0115fa1cb4ab4901b1ab150de1178bb2a84f153c5614b2fa7f62874377846d082a509c60084110176138c5978d5b18522d1c6d7d569013636ba597c72d165e55a42a78d10965f1cb479d88bf0cba21046888bf326ce2cbaa13cc0127e550963448a7898031a1c3448c00a84316847f2541789ee406aa03c6f30dee3352a00c2cb0fdd4fee20a83f709094fce6cc8d4d167e3074507c72d141d406e2ab901aa7cf330c67d839b1b1d4f8e2d08e34a7bb1b6418d956b19ad4f0e1e38380a777057c8fb53b18e5e227a9d6c38707060b8c14453a78dd650529cfc6e107054e7685a82611cf14e1e3759420a6f70e5c1c244ed89da1c429bcc12b2a5d2ede610822f176d4db614282bea6cf026c248520f8f7a483a89ccd9b2272364a9afc70708e54d660f19560a6af1bbc89a5355873646229a9c2f7231148ee34f9139247653429a8c31d0e061ba29a3c6e10c914d163428880a68308bc14b533f8dde220299cc7690e1d4c8618e8388a07f1c1444f88af282a1c3c2a3864f207e14ea7f3c72d0dda30547f38c1ca5c72004971531184a21922962c85310ca4b12986c69f0df21d22984c549260b13c48dd48a186362284a2052efa3ea4b8e36783269fef078c7fb52db82be0e12963c747231141a60b99068a58b44e463b8fc518fd41a68348384a57b545c28852b9863a52341d5870306d20f1c1af52838e060da41af527f90c622aa932c22924c1498e0ec9424a4c3183c20c9448a45321c493d52138e5a1bcc84d520babb640ea8b3c38f0b1a430c23c816d1c0a1604373838305c6127c20c8289034e459c012957aa3f70c743838362a3e3151c8de51eb89fe55b28e9c7092a1546ee37694f4a0bb417427e5167815254ea8aac3c7134d454687a8c1ca293324434f8c88a28f321434f8c7ea2871a4c81d514186360c9a702c58f071e3812777ceef0e6944ee1c58148a27317c434f8676a26f) (ReplayFast.packedGroup 6 0x103c0ba94d5094a46343c394cf1e36526ca6fcba3045e3032a4dc7131156200ca4d94d786361bdc19d4787a10241ec7758e3f00721e1aa6ac563223d009e11e80269c0705a40b3816d012217f42fd91c11c064d9a9a4c75719e1464e9a491929ad31b942fe93ac8caf195c6b78d690d3e35aaa67cb9d045e3022a5ac6e92bda4c1255cc38f07060e14a1d832315710de62cd868d0dd2281c19283792382121c257808f260a036c06e93a49a2f051490946579ade35a468b865711813be66c084f11ad9314e2878d6c989f313c62b8c830a9231c2627cc531df2153c6274c5398a6153463554ad8a9e3262659ccb30a9a3272a52caf1158a152456f54a3a946152c2a78abaa9472afc2a68ad8a937223c65d418581aa06128b3d1671c1550fe047809501960364a8148ff80b223fa269c0a928de129426980e6a877024401093da9e371c6c78d4225844a2ae2955c067078e3fbe98283809c33281ca1d91c100ce01a406e86ad0c992ae6a1f936693ef024401593ac911b1bcc37b86f519a11816302840b0836223427b8e190e02281c47a93668c0b18142cc89f68c0b223420d8411081610547f784f71516181455c92ab0a9e2a0a55cc31d22660eaca46870901220f1c503836700ca4d9a302c88d082a10447f78a8b0b320e3c3ab87430c0a28bc9558ab90a9e526a55ccab918c9528664785a118f1526e62b8c591786315462886eb0d163c4aa48c6eb1101523e2f886950cf1508e398872f18f14fee5e48c79188a31dc17e869521f9322632e865319114aae955942327f6197462c8c4d13ae3142955cc01291e30049558dff15254aaea038c55191e4aac63c548f990232146ffc6971bfd3c8e79186e89c0716ec701543f81ba0a22a1bc38f275a06940d4801d03e602da909c38f24260e0c0e381a4a84f197432f8b60a847197462a53fb8cba314a7f7cc8d18f631942388fee9e0f1bac78353f38d16318a9edc383070a024c98253bb8122024c1c2537b8196035410193c4a6cf0e3c982803502d24eb24f0c9e11b014c16191832500694bde048808f03514ab62fe82269bd70e3c8fb838501a237ac932c203034d47fe37791fea4bb1cbca5f5213834a06a407d8202a07f1cc43978d8a9f7f22dca114c2b85fa0efa60fc2d9051128766008c1d1afe340417e8731231122362cc888d13ef13e450e816d0b0a13244fb4a2d8d2e1becaf04a29a2fa1bbc94049f7882a384a4e9c6972c3122364e98415145a277451486ef183e22346c78da30e6249744fb4c1f93a6105451689dd0b3e1bbc6a88c211b06366423887312306229439a86d50db220fc4008f3d09220a441934a2d93a610541c78411145228b460f8c0118562b4c57486ef1e2711c48134c2b8822484a60fcc0124ca2bea516cae315de274c20a8c0114521cb47df89e09453106c20584f70b3e166438088f90aae147409d8a07006a470406a85ba940f0c8c2fe86e893c31bbc6a789ef183d275e2388ebe93a7275c4ed89d293bb2774341868518092776614868b1ab5276e340948e93a7275c4e9888d13b6281c6c78a03207d276e3778731082a229441f89db13ee454420a89e113ba40fa4fbcd5d185611c4ac449db945a28a481f8da2911b223420889db0e5e1bbc44f88af1e2627dc6934f138dde1cbc44f88af0822276c20a8f1322a311c4ab44f139a2627de32e871293b7153c563488d8dde0f0c44f88af0822509c69a92171b3e2234a03871093af105460089d3255a275c4ed8ae91c32244c81f49db8dde1684396838f114a22f443d916510a645424ebd2ad13a6275c6c589f713f640fa4ebc72d0dde16641c785a10e6a22f4400885313ae55bc902809703b2069c0d5815f02563c4c2b749d7882a276c4eb903f1ab14ab6208841513a64994909d2ad25ee484a6ffcdff2ae94bde2a78abca5b717c434f949529a14ab6377838f204e11c47868ab98a9e2ae2932c6f30e5a1bbc44f88af284e1c4291dc6810d1230528bec681292145568aa86830d0a300a8aacc270d1635628a8c6970e921d3c36586cd072e19e42b7827325b54366333872a98031a0460050c38d122f6a84dc7712c3136d60f983e893e71c244d349d38dde274c6cc8c211b061cbc34284151aa227be4528471107e56224e9caef0d02274c4f989ef0d2e104468f8db5207e36024ead5db0e95274e20a8aef1f7e1a0439686ef071e229445e887b22ca214c7f08d4f13a6275481f509986362e54822c22f064d40fe20d84110816166427b94170aae515409d903f0e0200d419186e8a07f17f42fc95a89fc31a5c238917d12e219dc13983970daa0e140af917099c3338481d8ca69f7f1054208838f0d021cb43778fbf08e23c647c988a50e6a3fd418c883f10021974193849105222fc27dfc6ef1a1e19747fa4f198e5a11c47c988a5117a09cc43d916507020e5c4b84dafa9764a6a658d437064d2d1619286e8965f1a6432886b8941f4594986488d8bf228ba0c2c0e103aa47da013c18508da36bc7108027180e302475f8c0e804f06143428daf0e5e1bbc23691d7165e283c01388a510f6390c6ba86ff1119009e8eb8685071e1cbc377846d204e1a5c013840519d21d4c6788b45090600cc07284cb1fc2229478c8d60880b32c417e90652415009e8eb831d25721c0c674888d1ac2009c2028b44941f06146d791d70d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1694193822d05221d7c33c86a324f5346e37788bd22ca22fc42d8d870ce6412c69b91ef1a6519ce3778d591aba32b481386fb0b420c6c2b586730e91315e600854b07861bbc24f8c531e1a3312629c54b1fcd28361c78605168a05d45b68a0c942351149124a0d87861bbc45f88411096216c62b8ccb1a9e366c5088a0d1df236046cb8d9306361bec8c1917f08e2124462981bb0bee17d401f812f02c305843d8801498af1bbc1e188bd10ca459445f885b18ae346c2a68d291a1e3f8468f4d1b8dde22fc425849f244a32f25a2c3c30dde2d145fc8d1b1ace34546b286f32a99346e5fc86ef1a823c142a78d1b1a393c161e186ef1e0a127c65b8f1319753c163778d1b1a852fe65fc868b0d06302a5fccd3f0d0a2fe25a2c3c30dde34ec6af8d6b168a45425fad18129891aa630286a9189e10847828f8b17e947be2388fc497eb3efca11831d110222b48a48bf518f545267df8fe69fc71cf405b4bf598a2485c8dd8bf518ed3efe89b93f317993ed65c5941318ce11c46474f058c0a3b3e62d8c6913c331bc2388fe28d53108435489e09b27353c77c8d8122e2365a4f0c6051ada4554377831d071e27846c98e199a1a4eb205bc1a5035203ec05b4d93a07e22fc42d815f15d2361e5c594131aba11c46d149e1a2aa40fc4f08d969adb4554377838f1aca35b46a0cd771a8211c48138d7a93e70eac4f94d7389e245c2697c6970d71343600e803308393226398872f1afd2fd627791d28d53108435483c30dde18145fa89dd18ae152ca0a86cd237527be6b491dd0c1d1aa630283c30dde10841c786a91a8627746b38c0f13de35e2354c6ef1912346c354886b0a9e34343418d1890d71684379886b0e21346e786854f1a1a34547898d1899131bbc69d8c091abe35ac5a289ee87871cbc1e14c579a56360c2a68fe6981b3efc40083270da61b3ca0a4bf598021bbca518f0c971713c4a804b6d96da1a0c3428bfc96db35343458c1c968b34ec3418d6a938b17f42fd93668f0f0e3c6b4868d0c1e10248ef93668edb1c6c35c4657a97a1c3a269c7310e5e358a210c40f269210841c7859b19e2181426984ff0b0a11ec20c8ab907aa51bc0d344d38d1a166c9a4943f08420e3c6b48cf10c0a10649bf860f0812193c3378ab90e0a0f540d2812b0cae13bc269917d207e1db43768fe88edb2e2c63844d38b361a341c784211ad250fc20c937f0812183c33787050cae13bc55c83970c9e1e1c346838f084235a420c937f0b3633c49a4840915720f540d384a50c1e134c3374657968a3862269ccf108322ae41e983d5079e0ebc1d683970e0a1a342cd943f071e35a430289c523de4c1421c8387078e45ac5d28c0f05f243a2210d3490d1a05b420c84210122380c2048225291a103c3078cf10c0a0e3ca6f922d072e0eb41e783d311a208142698b6d0cae315c5b78bcf2292322417c91048caf313ca138c0d2935134e346934902da1064701842101221024112948d0c1e0e3ca6f922d075a23441cb840f0c0a1bbc32b917d207e134c3b68d8709e246ec2a48f331a5e2fd49108d3689a72e8c68d866109a5195e346934902da1064701842101221024112948d0c1e0e3ca6f922d075a234467883cf072e103c32b86ef111a35cc2a58711115a2114912850b24761b44a0a4d739f6a35cc32f8651176135ce102912b0f0e1a5c2788d828caf183c114816d0c0a195c468c7050c92191421c86ac8caf223432b8d931ae6233c46887f9115e0c9c388831b2959364e65d8ba51d9e35d26b9d4852881303678288ad116621143b5922518fa31dc91d8b2e97e31a5c7a1476da07e1bbc6658d931df23e7c6cb44d39ae635b46b28d7b1aee1be434f85a123d1108626980911c061024207864f02d205b4302866f0e0a3864277876d189e1084285884910961dac45a871322fa315c6488b6f191a2fb634b9032884331a46378c7118d631cc34b85a108411db60b68e030122102438281691c3213bc20786050eda45f481f8b8b294a46ea5c5c6ef1746303417c94728edb05b4701838f01221024955870502d23864373838104e6103c302876d17da152c2a68d290d0234ac5c58bf10d2e53d25f6d34117da533e6b7854f1a392fb65f6929b115a1f9c3fc94cf0a9e450464c53418dce1c141b385330c9a1a4c570929b115a22ac3f39165299e58642d08ad68edb13bc3b69340a9eb0be46d753418dde0e3c373838104e61c4c45687e729ea276c5d28c0f05f24d02a7acf0d0e371a0438d54cf973a30246b594cf0d020a5e17c8296a9c71c142dd852f09a219325f6d4cf0a9e2fb2a6fd2bf046e0c8c1c054d59996152464f4d878dde363c6c58c172442361a78dd4411af1134e207840926920eac1cb8e030c9e05a404886050cde1c1470c84ef09a6313ca4d850b1086212c8b288b51e0a324461d8f1b1919526e6378c71111e31ca269c4090122103c33787051c0605a470c83970c9e181426984ef02da1e1c81f94a522fa46ea78dc6fb29091e1e3b6854b0a9a1e1c694476d8eda1c4a3c3cd2b0d2e2302269ccf126920f4c1e783ab06fa0eb41cb802708120244207866f0e0a380c0b48e190c16193c0b3816d0b361a343028175138a4d9c10395af047218b43198f1b09a612bc8c68787299e2fb42a794de97db2e241178bec89a7271404884d30b3e5294b228ae09e37) (ReplayFast.packedGroup 6 0xbe45b748c38c0a11bc2478c831f1637b2247c48f0c0a0e3c04c816d084211bc7c5858f1c42167c77a8c011186353c77a88c30a96170a461cef518de364c639448f8c0a10842378c810e5e3e2c6008881119e02642378c811c423194642446f8842181404c816d118644cc710859f1432332c77c86ef18020e3c0b68d690b1e287444088bf119e2104509846f134a357490281d9034e13fc04b858508da123a4d2c6970df61d22237c8bd10ca22044678893195a335c4d28bdd13521a5c902874f0e921af40d986cb05fe4fdc237867694273be46d18cd314523f9437d8f331b3a284c3a44a1d9df235dc65c8a1d1af5332e77c86ef1802365c6658d9b143b1bec34b92d0943302644618e210b3e108450c838f02da44cc3778c010b1e181450e854b1a061cbc2e18d4f83b254840d24d038a961bbc6008f0d15f928763778a1d0e5e220444f88cf23ea274c9028cbb03b24de250ec6ef1af232dc396831b1e0a481250cc09902da108460088c32266340c3778e210b3e2bbc3978881119e274c6668a1514320c6c37b849f143a153419183252ac634aa681c0990dde10843028c011ad61cbc7108d4f1add230e37788c31bda340a782c31323fd37b621080991c423be41c7858f0eae1d0c0b681850b3e45546f6920503b255cc06580d1077247da77cc72d0e5e368a6f6c38f02da0c749d684ff0e12281a6f5c4ff0dd1340e461842122aa1bbc6cb8d030e5e220446780991b2e05b41c78e211b36167c34b8e350e9e3e946654d8f89921202461c38f013205b42c784210c0a38842cf87570e8637b46f583971b1e300437788c3181e35e492e8cf29bd70e3c2c7816d030a0e141c180930dce37ac2c24ded871e05b43778b6d1bda28646828d9918421cbc17e8881231220541cb83c523ee076406895729bdb2db40b6858f071e1cb44618397070a0e0c37383190b0a38448ff812b016d363e2a58fff0256361e05b8d6d80a206a26aac72f1101353e34b859f213531962cf89d2911f1a5c17e8dae82c30e14139867881331084302809902c23e2c7df8c6518d231d463d8d550a9631e41c78c7d1ada31dc2fc86690e0a10d43248213078e0ba435684d1291a223c07183870dce0c947e4488f8cd217e421a821309a21c141c7816702d2353c1cb888f0cbe2d9a6b6cb2f2972404a6aacc750c0a31a42a58bc928463114452889f0ed622bc17e915f20261af43278d6d18ed31960b08d55191a10846328471190618147df8f8b071e409c6484d6d8d261ebe2fc87ae9aab10840b086051f1635547df838f1ada361c2a58d8e9b271a5c84d4d8f871e181421081611f163efc8a48d8798b63c4c6394d6d98de323c2a58f0c9aab0e3c6a08c849a9f0e043738fc89a83320462f8fbf284634ce45f88bd10b645944328fe0842327bc19183252ac50586210809902c208445744d25a28208bc5d64c538426309e1748250980748a433246a9886a11aa339c31b23fd084681f86a91a66309c2a384f10dde455445e9165117e216c1c78d411b0e057c108867308e2460c7e293dd0b3e349466b4211a07e455445f885b1b0e057c18e838704e6314c1088c0298a713c423891831f8a3f2c2cf8c5284230c741c183b7070e0f1c6b4903f22aa22f44328d5d14221c246aa86e929c608426a0c605207e455445e8865117e216c1c78d4f1b2611c48c1815f2272167c1084c27a2aa1bbc44f91f5117a459445f885b184e365a425c84b2989309e613838f1b46361c2d0815f1fe2309c18e8383072e480c3678327045e2ef2699c6a922aa3f9a692d54b18a708446d046a98c0a35b20b0c42102c22b8c62986a89a3708bc5d54c538a96300437783c318a61b34a0a4c5797c2284467b4c539802152c1e191ba968b085c60f46a98c0a2b5a0b0c4210d5205846008c52966f2e2c56a4a138d2619a43d7c435042508466b48669086a1c14324853b078e37b20b0caef16da1cc45a28c570dde1cc445f885b09e245c4044889f23ea22f440181750f5e08445098ccd06361bdc19f832702c247fa108c6ef0e6222fc42d9171011211c444f91f5117a21944019165071e05d43798b3706360cfc19391ff00be0586108804302c1315e3778b6d113e47d45fe9099194d2d1618e87310dde2db445f885b15de13c41c78acd08e245c40af838704e63cf436586d7143b0e3c9d6801d0dde227c457870f23fe193c0958fe313dd2846910869f0be25252441c3971439212e2df83c48d53212c354860517f22b742388ae10dde0e3c813484b8d5218143778d430e622fe445e91651a7e1bcc2d086970e911aa63028bf90e621bbc69d88bf117a216c8b288650d5235ba0b0c7312306220c8b881bb0bea044c0b046a98c0a35ac1c78fe08133108404c8fbf0c0a313c3548c6518e231ec64684f108e21232354c099084218143548fbf189e508c7c58a1110965304619484b9f7e508c7c58b4509e2123491284711096541461c4c3189e212349128471108a5284a264b459f7e53046174a118132108430286a91f7e313ca118f8b254213f461840998d52108404c4a0d8a921236285848d107e2122351c6f714210266302838f168a28341e186ef071e315c8aa88bf0e6a22f4420884b10de20044328d1b1a4a330c6c589fd13fe305c6a48d8f0a920c6c8dd85112ade170424686d509e613d409a8099096a)) (q (ReplayFast.packedGroup 6 0x34d46cf865316dd2fc66c28cf91a4651a460a4bef9af234d49848d8c976f1bbc45f885b1102233c55c8b8b1a8e33e460a8cc107364d5cab7829323112ae66b18cef27c632da46ac6e7064a161426480b78902007c0a280b686f310841bc8c0111aa1cbc333866d0c9e1bbc4408893157230848af8bee95731cbc3778c0117e128766a18d671aea28262388e428e2b28246074379884219b4302838f0d1a166c678943f0e3a1c541bc816d22ce35a420c840909fe52d250ac38729020e0a1bcc42119e21c5438e859b0cda1a34a1f88d50cce193c0b08605071e10641bc815f142a1b9c3728409260a52d4a5943798832108467887150b3619b4346943f0c0a0e3c6b484091572287437393052bde0de250ec59b071e2eda50ac6810e5e1bbc50e8881117e224c42d8a1517da2fbe5fb8b5d17be30925f6cb8b17de2fb45a94a158e5e1bbc4408893142a457c610cb8519b634245efc6952065285639788bd10ca22fc42d8881112628445c58ba918ae1a5c50a4a1d8e5e1bbc440889314122f7c6078b510d2e0c0435d4a098e5e22044498a091aea33cc34a89a894131cbc45e88651102224c508869719da26a617e86ba91ab108418786670cda193c37788d51802138c5048e210b3e30844d4888114391d3e9d685070e9d30863968d0b18520bf46e14a1d9126233c61049a9871e05b430284210cda26a2504c4210cda23542718c010cce193c0b086ef0c0a0f0c44088cf1e3628740af8c8311262dbc4678a09040a2f3c60d859f07363f1a641c38f0c0a26a618e8e1891ab108418786670cda05843778605071e33c438e871f135223540b691670b3e320c611868917ca2fcc5ac8549060243aa641c72d1a1630a469a82fd0a923712611c6670c9e220444988cf143230865b78bcf979e1bec71a8fd90e912f3e7f28cce91ab058430284210cce33c438f89a90b3619b432786ef0786106446a815f179e102455c839714122114440923b0d1248942a48bf29413233c5048c1517ca30a49f18bda9413233c4498a0918361bec3a5915f1fb1306e6609421199d2f3e1c7831d176f4eb40178d1691ab1bbc50e89db24762e2c2d0885b11aa1a247f28c22943b0f0c44088bf1126216c50e8b6f941230a250ecb8b1b0a2eac6918699206528268af8d0a935308141878cef181635e46b882fd0d3243ba3a7c01d1a2d058637784210e9e1d4c95c8cf116da05846cc8ccd0e5e1cd4400831b176e0c9a0b0c38f084226a43a7875319e228243968b6d0dde220445f88bd119e216c4328697143a3f845718e210b3e058250ec38f0c0a10844d4874f0ea633c450486970e5a1bbc5b68881119e4ae469d8ca70df626943a5859f072e38841c28d4504e628742b48f9294131cb45b692b90dde3074664831b0e6a2004658488390c622423a7c38f135235a437784210c0a28245b6874f1a0a3664610872f11021cd440a889310020bf44418a2905f63332514c31b22820f14194822903b204ac307873d0349220e327915e8e9f28245b689a90dde10841c7872d1106284c44088bf117a233c42d8865145238842cf869702c31d243a786cb072e0582514c38f16da181434b82fb19c23f845e742fb863a4eb44f7801d00661cdc99d841c85df0bec177931a94271cb45b68421071e193c3338697110222fc45e8893119e216c4328a131c42167c9868bb119fe306c50ac2f70d75284e34b86bb16de2ff47f08c1091071cb45048b6d071e26a46b486ef0842307468088810e6a227c46787ed108e0bf450a88831c42167c7f28e351b22332437f831d07064eb41cb8a130e9d220e60e8d0105fa18146b58d4d16da0e3c6b486ef1afe13c4441827322f60a6411480970c1e1cf4a9f81a891071bbc4418384942b193ca394a0993521bbc2108a090e5e1a0444088931452341450a8c210f0e0bf432786670d762f8e34a8d9494530e3c34689a9083228a44f7878708120c745c0c0db01ba0ee455c4a29883210844d486ef14121cbc34088811126233c333869708122ae41cb94d119fe28a460d4a09983a28246cc8d0105fa1e1c39686890c9e199c4408d9111261a6435d47878b361a342078419287e1e1a5aacbe306022d525b7c2fd170128666b484ff26a126a62108605071e05b464489a90ea633c45b68aef1432057c5718a1d8dde22fc42d8a1c94331bbc44088bf117a233c42d8865143126a60b68c8902be1bbc302838f13522db444088bf117a224c467885b10ca2bbc50c8b6f143a304467a8c6585fa1a5c35e4bdd97ba30ee39b933a97bb199c2fc860f28ae558c21a82150c912dbe6a88d731b0528762789171159928666af8d3b1fc235ba4d4c16d19121bbc21089a9143a1a044408735117e224c3f6885b16de28625e7ccf5207632f250cc16d08321a340af80911a0a28546108d8305fa2714a098a190d2a19d46ca91590cce4a725b7c16d143a322437786811102224c34b8a7516de28645c0c2f917012dbe34b8a2985fa286250ec16d1912057c3778d7f183a366468084f105fa1a2444088bf1126216c2b792c714331a2435e4a138d261a646c88667049e19124d4c16d19121bbc3028c091ad633ac6b7871b11870bf434b9506891f224c448888522ca1d243a786cb2929108604c816d084211bc2478c8d179e30046488e210d2e167c461913318762694469876b0d7a) (q (ReplayFast.packedGroup 6 0xde61e187530dde0de45fc8d791ac622042d0886923e217021bcc3c30dde2b9c1bc868b13ba2fcc5c5854910ae211c9124379917a214c5c5904b1a69009e23781850ea60e6499d81df0d060f0c302846f030a1d4c6788399044a057c37783c30c0a11bc0c2875319e2077c3418881112622f4432885322ca0e640b0838f09c60de401384051fc21a5c68a90331735101668e8d6708e245143308ba486f31bbc34188bd10a635cc575888111262fb434b86bd05f2297a0efc60508de06141cc81df02c10c4e398872f1a8d077e3a98cf12c060f0c0ef8d5b1a7e32ac6a386fb063630042d084f10dde0e3c8bf874d117a17bc1cb88531716057c9cf831283bf1d4c99d875319e2580c60083c30dde22f439a822522ca214c400815f03be2cdc6a1837919450e66210818502c20e3c1cc858f0c1205221d0c86f11350e66302875319e219b4333864f18021bbc1e1888111260e6436086b90d2e1a545dd82f918490e6637783c31102233c4498f1b0d721a9c2a48fe715cd0de62d089a485ff0c045a942258dde1cd4400838f1ad2386418c91ff064e04ac114860f0e7a361a0efcbfb194a45041178b9283271cbc45e88651102224c0c984711c86457ca39830116ad064e8af8beb17fe2f7c5a7418588420e3c1bc81930b1e05b4710859f030a23e43c381df142a1b9c2c281e58992384a0efc16d071e10842c786051ad20c743a7935083270f0c1bc81610dde1084302819303ca18442fc86ff0c26234460087351002077c1128cc5183245041178bae844b18442fc86ff03be1bbc1e18c010e6a20041129151195e45041148c3b0c1d089637791511a864c2468941df87861bbc60088bd10ca220446788930e16077c11286972866101421e839917c2324c4da86fb134a1d2c2d285a30d721af41d082ff05f2300a202c697117a219444088cf11260e645f08cd919be1524ab791bb0d7a1b541478678873340eca248bd6844b301c67486970809077e3778c01117e216c44088cf071e077c81385a102be11c418989a5194507960c983c306f2058437784210c0a07946008881117a224c43282250732287428686ef180222fc42d87351002220440a838f09e2170c6ab8c251a1233446b982fd02be35a451445c38dde22f443287150636170a38ac8bd10ca552c2e1ca09195d0e6637782250786300445e88651102233c449838f0b860e643738323064a267437c869f0be24c343a586790b3e0e5c139838501221c547ee80692ac51c564ce84e30e29267665f8cf710ff1a5c81d4715840a1a7c38a8cd90ca6454a38ad03b17ae51a464d45c3a04e1684238930d19c638d465442258786300430288bd10ca22fc42d8881119e224c1c7831d05f6057c11283990a1b362460c8cfd0d2a51221cccc5725b631946094225844a28746b98ad4844b409c2d08b8b08e24c3469e41e583260de40b08399081e181420c8b8102be1a041e186ef0a1a07946938d89183233f417e90f083cb18141e184191702057c34080910a1a10240b481670d1a1bbc0f282250dca4c14307899d04524d5a112c3c30dde22f443288bf10b62204449868d083208941c7838107720374930822917da4d5c5088cbe8a1b1bbc44088bf1126233c42d850d0b8613c47f3854919423e7c69845c39aea33cc60794691a3914362d08b8b261a1a5c65a903b19d90e660c9837902c21084340840f071e0c744fb841907861bbc30283990a1a359c50189c50b85143618e850d1fce1524563450d9aea3474329871487330e3c346831d13de057c20c83c30dde18141cc88bd10ca143470185c3a6a213bc8dd8549157914366038a111ac10e661c7831d13ee168445f88f910b627142b784ef26a107966038d6119d2419491041dfa04e2e2c2d0847119ba38d4651419387860de40b086ef08421c2c302838f032618442fc86ff0c26234460088810e6a22fc40a88931002216c2e1843d0a1a35e46858c29144e363466a82fd22821b0435e8a29078a08bc8c4866502be07940ef839910fe5034a09450d8dde22fc42d87351002220446788150dfe17e41c78ab90a1a2ae45c5843519f233048a182128b8730041e18bef0dde300439a88011102233c40a838f15722edc286c15f062633e460a8bf119810c4e377889f108e1cd4400838f09e216845b787370e7a1c942a3850d0626170a5b7c9ef0c1e0c6486748d188421bfcade85f9071e1a342cd8419081e1e1c307943f02ce10249b394df042a4c5c322461388421bfcade85f90c0a0e3c18e935113ee184c17d816917ba17e49a8831d0dfe18141c794570e6e1c9c39285210c920f1c425c3470701184e1c7831d13ee56f42fc868d0832183c204936729be08541da88d0832718141e186ef10962dbc60088810e6a22fc40a8893119e200442d8f1b179e342c6148d9f1b1a335417e86fd09e21b0435e861303252f3e1c78bf718362f3c0af8cf9182a35a45f8c2fd14512f3e2d08bce96df181420c8b8102be2fc42078b6e97e31c6c4ed923b0b422e2c94c8bce97031e1c2048b80909718141e186ef071e2fc460082fb110222fc0af88151126233c42d8f1b17ee342c6148d8d05fa212c7f34bf798022e2c6c28cf928b230525f8c40f071e0c7434689ef02be18145b7871b13b648ec5c58857108e43149124b6f8786220445f8893119e216c78d8bf11716) (ReplayFast.packedGroup 6 0x310626184e492a301644a84c3f85d2094a61dc2d526e1237602f88dc9873099c12d8e50986339f4612d0ed04c242ea611d56318431c2428183210dd12ffe2cc84fb006a04ec28e4bfb97fe2feca674c1b816254da603d56d0e121b9c1af4c03a9aa32e25ffcd371af615246cd4bfb8a9a152c6954bf7a14a570c732482580c220925f8c05502892fbe2ca904097db046c08e86e897c7199c37f864897372e6c85282651cc92f7e2c7857e91ab235481d4bdd8232069a5ebc6e9024215020b0c5a102c12f3e6e09472979b029c0d34bc78a0e16025ddd62911252ede34394729737098c1368e5097031a1c7aa4b7d8602225a5b7cf972c312d5e1d693a296a729c42a68a6e966f2b742a68ac2957b1c143224ab98a824ee429d4a2d88d641bc8d64a2982da1612513c0d1019e0ee250ec01d028a4fd250cc7070c89284e396872f1af128461cd83be941f1a5ca5d9574941b1564aa04a098b623882501c6ff140511e61da83b708f1280e3a88561243127de1cd87711f0511e61c789f7004e05b49d691f3004a039c23c85b31c15135e26f84d701cd27be2cc851c93c3025c0d545ff881a2fea239c70508e5108e2ff842291971bcc46549c58d2e19e24dac6e50425228637b88a0934f0e6c34b920a933b0c749e189a6932f32f41cd8d8293271a5c5f1498982be06924c3c55728a9260e2ae872a92ff220440a8f3691f338d446ad20122811d36377874d0d9e47fa44ed4e727591e1e398872f18291db644e86c08c0b23441df44dd8482432a26ac5f10dfa1a54210c2410c41101626a84dc857701a415d43258a7e150426685ba832706940d3804d028902de17487e28133015c11b4027832602640b680270c0a10844c18c6f1c4202dc639859f0f0e1a5c32786670eda31b45078890832702640b68027071e1bb40c9842119022f2c4c380b7190a33c43c38a190ea6199c61a8c4718fe0e6c91041938dda02640b680270c0a0e3c0c9842113122f34344832519e2459c3c387530b3e3bd46114193813205b401386050e5e10841928cf122ce1d4c2cf88f90f0e193c38f86670e3a19b41028193061e1524202869722510c9604c80b78c0a3884210838f02da35a42c7870109fe16dc3748585064a02da468c76b1031230e37a8ee11c85215e32f8301103d210e32f8b708e9f042410180e309d1184e17e82f916f9084640a92ba830b1bac7864099804e08446408185081e084404c81850cda009c60094a12ab2009c3028c6f0dda2f3464783c3189214344408699119e321c71a8613187108460c2840f042202646008605030a0f0c013866d18d231f437686972ab22f242868c448e2b0bf417c8b7e84230614207821083bf1aec44981df112108461088605004e0e3c6358c850dda3502108c0990422061417dc66d2ab108460c2840f05f60264013860518e6061433689dd0786009c1c786ed132e264c45e88531f6a4cec0af873704210bee04c8185004e181476783c30dda13c417d831d226e168445e918322ca269461742fb8cda0e3c37691370b420f0c78c88bd188245944298e351f6a30bc0af82fa8b8713242414185830a0262247c2f90d750e6634b8dae86f3214c0af8d7283bf22148b292da830b009c30281df0c9e199c0c28753257233c460084e31d9e0de462f8c8118ea32142389147258a224435c437986f2528462a816118f10de6600820506f231f45e48c7716ce30cc34b82f9048243f44b090cc86f30e6462c837918cd0e6634b85a107320de463086f923d10e664eb8c4c830b077c333864f0786009c302818519e21c741cc8c81188e31ac5e58681228e1bb4237c2fd112d0e66187820507860e646398c430e362f1c637869705fa371ca394399861e0814202839918a2311463c8bc90a921a5c17e9102880b08146478bd118b2312c645854905fa1a548814399861e08142d08399179a31546248c870a920bf434c9102873308141e18697032615248ab91952299064e3768bc3187e1a14a7b915e830b077c333864f004e18141c78185190231ac64286ed142506162718c01061e08149fd81851882316c63186ed0325077e1e180270c0a077c2028c851902311c6358bcb0d020e62202c1df080a1064346859b071e50fc20480270c0a11bc5e38c6f18e631a44c18c430e361a5c17e85a1260a123c35e446f83be10141e180270dda11bc63c8c7d1792311491d88c28a1b0bf4a83446f89e211bc2a4850b1086214c28685a1171623e40af87868a1b276c7f3446f8dda009c4bf8bc318b231543c386850b42057c5fa4405880a009c62f8605080a009c62d8405004e3174202802708de15248a4446f804e3132202c1df004e18141c7848907863efc2028c85190231ac63a86ed1a6510162448fbf0786061463c8c7d179231a462283998dda230a0c2c9e109123efc1bc818518a9077e0138605071e1d4c6788fbf03be321462f8c6b18ea47c464092251092210c43d916510a63f820efd60303be319c6178c4d18ba316c63185a10a9228b20efcfbf1512077c4f083798a9230c20efcc5913ae31520c2c4710dda13c48138a0d18b1009e302838f08de06143a98cf1004e05b42c78e2103be4eb4a1b8225803a00bc0a241df8b1e05b41c788d482c315249039224804f077c302846f030a1d4c1cc8161004e4cec1e1875319e20de40af8c010449)))) (q (q (ReplayFast.packedGroup 6 0x28947f58a1aa4171a349304d618d2e3582903c72f0d062202902c38d05420b741c381cd01cd480e1c69203050a3fba901c03502e24f6a900c2bf23ef03f405a51f38e5e1a049d34a7f94fe47c654d8133147547be37b94ef2281213e410884ea3d34c2c6cb461f83ee179a20fc61f1fca107c2cf853aa3ab08241638246a3831294a0451958f02027a8c2c1bd0a35460e2a58aeca3031c1c1b344218dfa10828bfd0bb1fda0cd488546578be21a54328865684df4a7c13750ff84e643fa8bdc39527a545c614291cea15b0154a2a50758e62227a72dc68f0c1d33a667480349a2f134468b4c91839e3242201c4ff08050676a53819c9c9341d472d8e48a0eb41d4130825d211941d683a82672159459e3909388a2af0c045a8515580b603cc162931aa2a300cc0158025003a0e3c7f747f39fc6099c3f951498b161d0a8a3c5a12c3145162c4859502e5450e39e8741057944e60279470a26f515402a91d48d47152c351510380aa4a5287ec6f72a4943ce37686ef150d43c69d487d0a1bb046408e85809a33024c1728d189da705f40bb8ed29c1f441c30c90ae84930b4c12449718976383a469c0eb00e91dc6397868111a621ec33b89710d8a1dc2469c8d3114a1b0c3a54e0d8e5e383286ad5d92ac1433e2f181090bcd3d6637688809ea71d442af87249e8f3d1c7584f419e823a9a7a3cf5902f23d1a7a0cf4102f23d4a6b7cd6f0d8143163449472a13755140734fe3807a3f8a84cc26d00f141ee01e8072a0df1a3c8e4506584c234ca825c25704a60d3c90d502780720272809c393034d3eb622084431f593ffe2b281729feb015409f47f38fe60c1a7f8c6270dd13f8e13380709fc30fbc25984269fb300e40394fcb897e384a7e4c7550b22549a7e3d3031f8b52341b7474d8e5a1d323eeceab1d4a1f747544fb583624adc0a64fb1a31a17b27d2c1790082027a233c10508cd3e7e08081c504053e5e3a885ec9f2717e494b4f8b843a0b841284e039c06095c09180e102b93cf608192ae808f011c0a24f3b8202080a799d40f084e3c6e006801323453c6655b8af303c6293a789c2df25e2466a0f2c58503ca1602786c4bd0b810cfe02e805f067d1d2619f8f0d00ba4e3234dc69b0b461d22787c2e904ad16ce2d990f30afd2d5e1c585810b0a13241fb8b5727b5228637788a09a531d4469449838e02260a786c33b067e06f4946485f8dce1b8429f45ab94ea152c53841638b56058c3d6885e9acf23046d783971acd111e223870c9e0b140c2a04ef98dd63fd2642c697190a0fa41768dae9dc3015c6404499893251f22b0c7510ac21c92612c06b17363092744c61d0c2e44525cbc6810d0e2e5a253c38f070a024c8c2869123ed06760ce84a69d031a441874e1980b64baa701d21b04a937b631993be9b8f00ec089817701e2058c66980729b8306fc28d4d9f820a018c0ea92dc9b37024c17080e69b2f12cc1f784249b2b044c0d781629b2716fc0da8eca91631e6c9fe88b0895b162c2564d9181e601d26c6c6872ad136260b686e70705360e38089be9af70e3c1c1498d826654ba276c54b09d9247e38089250e0a246c380898d0ca224ac7fa8681123d15562aa95f09adf52e43874d6b80ce019437286dd06c535a6728861d1ce92f8e2fc806900ce2f8a6b3c2ed07c9358632f82f90d1236ba6afc63f187d08ee01f823a9a531c046944a298b1e28a2696c7551a590cce07783329abb11547444d5981da3a02658c58919612f1e2c78bc699971a3c6654d5185ae4b3a481c3231205353e0d993f69a8b03fc9e44d4180ba58d269bc61d29c249dc1244d338faa1de40388005048d34c6044924a9a5701548f081409a53156c3924d27808e01fa691c3012311347602a841c9a3304249494d1785be532a68acd291a32153c6b54d138d021a1c6ac4d05a91a0eac14f83e89a07029c7d84cff8096020264cc091011e326267ec091012a1612677c1591cdd33b60ac854118ee14fa675c15906c533a66218c4a99c31b9ca2e4cdf8dc20c9266ec38f0122024c06a80d7274a50ea66dc0ef0f65336630785fb0839246648c854f1201335e37286dd06c1334e3d6877499a318f43744ccf872607dc9fa450f89e2143a635c7070c9131a69828c6a980731a46014c6b8b3231ac01a4ccb8bfa08cc3074cc5823a06a265fc1ab034e0464a574cb9806a05a49ed4cb38e124d3a658c5b1286932b684a8f110522437a654cb610a9e2da22d6c7050b5932860488093070d327e39d81aa993b4354aa4907a99374374875828f1e1d326606580d524c9320604a8c80992307541c14c8f86e60d7a646cc43190d2f1e0b58bc6990f13fcac24583a65e160a642c3971181026610c8098990700bca054c8187ee00d263fc6eb1e7509ee33a827a8807100c23f4c699966153c63447fb8ff60c9a63ed5ed296531e6173825298ef133421d433d8df60cf25efc58f0a0e05ac5ef8c759b1e16125efc58f17be1604240816b238131be37095bd260931ae09d8169242531a664c8c9d0a96327a633c70718861ba2632c03b00e5318e345829c98c304440d8924898b70fd4ad44bf797ee38fcae1906c84df08bc1374c5783aa14f262ad0eb21260a3486e4c51868a1502625c7090b59310e18f8c42989301449ae4c4781c610ea296c52d1873148c3744bf798722fda621c3210069) (q (ReplayFast.packedGroup 6 0x8c61188eac9bc70004005923e8faf1f5c74f4de18fe23ab26efc2671d4937760e8815d0a4e006c75b8441087e3ad46ea91a91d751fc66ee8ea30346047c75081b91d5e52c43f84ddd835e387c7504629810611a475a42ad855a3122311c6290c45326622783d89863528ca524c258a9e2b62294c5290a421ba25cdc52f0a6a486a2d5c5ab14f524ee49d8ae09467310ca2e4a258e1214fa50dca71146e04cc53549cb803e10ea4e4c055028d26ee16a82650f1126ae5298a5d026628d24d0d4ed29d20afa4b2c4bd1191097e12f90952176097473e425f92ca099412f8e3e92cb41b41358e5092b72e6c618493b9fa22a4a49ac25f04ca392a498ca6114ae078c51a48e58b76050407348bfab8e22fc70382611ef522fe49882631be91ac672488e50d6222fc72488e50d6238f2478c7010aae1c92472ce4904d209ac12f8e4e917f098c71c47658206020a2c1c4f720b10c3609991fe82ff22fc3de817e8043008432f88ea8343435471a4021804224a20a0c0d901aa025404885828043035c06a864f061a0064016802b00520084ad4855d26761d4c91080930e761d9483487530f6500863b280cb0282006406a80210c9e080c0478091034200a43d991bd0aae05123d9c7390e7632620a0c6ff0eca035432781412a26155c27b8725064a1ce489b4201811e024c39b873b057d050600c80290282008406587650dfe035c04780930056193ca8d88e504021c9c39b873b062a24d447842018042032c06b831500420dac3b2801900520504a8d88e512b6032c03f80d504020c34047802b0122193c47882372a621cec8de852b0a4214948e98341068623ac7dc89311bde37c46fb8de91bf61ecc6ea493184ca09b47b748f1811e024c15b88f1126248a2472c0d50196080476a88e4804300b44ad80d70042032c01480190056024432796030ea655541c5807f04a246f49ed8557079a0f2c0a293c51276546c11b88eb0d6237cc1348df692b710d4186493185220a3c7b247658c9e34a43b2492f87163282476c691230d1d96aad830d086a272c33089648cb71a24a5f45618136124a186c56101ae032c32d88ed12b60c3418a9530861b23ac49788ed0196035c186826b04da016c04a808f010a0064049802b012208dc4989081210e40448428ee920f2094c1a6834709660fbc22180eb0c223f3c8418427036e0b3c3b2495b91d624bc38188ed0c9e1cec4ad8726932354b479f496f9dba401c0bd8f5092b72884049809112620d1c990492f91da0dac497493181ae032c00c802b061a08dc358492f81aa035c476864f07725804010802d0032024439d93da91db008406a80d90196035c327960321360064049802b0122397c1f086e12aa60f2c49d823711d61ac6132826d04d641aa32dc56112ca09ac136826501ae032c00c80930056024432d86b126422884186823720d60d1c84046b18ac22594132826b0cb6036406b80d50042032c327909b06da0c54612465b932202448998e5f13560e5c519831b0df64b5a2cbc1e320691586476802b01ae094c50d86b101b2023c01480190122193c355955b0e0648642cb87510ac23d4c3928145125e28942ee81a11342196a497c95b0cc227222cbc64f2432580c06c80d70d5600ac12980d50196023c0148019012626ec6ed91430b36165c1008237028e24bc498896e9bb71a346ed49bb8056035c12980d9019613a4512895b13760c047354a259b4a289472e4ddb881e50fa6d3c31d1941369630b86152181289630c8e90943723b450d86b09443024c048831d239d268604780911bb657444d04a1f82f63b7a50dc0d70196193c18a96032ab523b6358864f11da178249ac2bd046d23b606c80d70d591ac6327926111da1ac4a7c4931811e024c0488935143618647318e41126237f250dc08f012602447268e391bea24c61488ddb12611ac64769219012602443278a1b1c76473c1e586b10dc2554c50f4a1baa1a23b690c88ec93433b5c7a3493b811e024c347925c926b379c30c8dde91db24d447680d901ae035404780930122193c1dc83e126fa1ac41c586e11d0e287c72a9553079a256c9e282631276378c71281791c5d24d647680d70056193c12880d701aa024c04888bb07c124be04780931bc224bc6ee828d1bc524be14782911c7923b63279219126a268406b809301220e14476873f125d2686512872f1356035c049802b0122193c50f825913420e241c28e3b13221b9439f89770c1e1a141149134926b486472f864f126a286c35889ba9437035c01585f90dfe4c424d0cda70c32369249ad21924ca2684358c0d701b21ac40158259126a484a4d0c0d701b21ac451089a114361a5c1cd8e84a4cb036406b86ad1fd524d630c8e54925f2e34b17465b925e24ec32d8934a4c3032c01080d501b2035c84d86ad0c8d49761c682bc91771b8445d48ed8c8e024c048838911da4d1a914c08f01263aa4752828d1d55488606c80d5012a024438085610e4a1ce42c15219819600648d64e5581ae036435780d70056096404a8e550126486472e86151435486672686751cb9485e0bc81e89cbf024c0488e369c77024c048838d070938de1c583848f6705e43d94de981aa023c71d8de31c6e4a246f44e3b81de03b473592891c5d37866f08e3b0526397a909ce910c2e394a743c0931cc602547438e910cea) (ReplayFast.packedGroup 6 0x75c03d81148c5318a475d821f1dae3af24b2ce251d5d2096319825283af3a7c03781ad01c2375408a80f103ae3adc0a9862f0ef201e40388445088200f475d8eb12b4a3a9210fcd5f019e00748d6821f1d3e075c94e8eb6822b3a8c0e38eaf03923ae40e18ea101c2087c1288d5f065e3af492b84bd05ae1e9c08a880f01e6259210fcea3038e070c10f821d0711075e6ea806f01e2209475e8d5f042a3a9401e80710ee61e7c71c81d722e938e60d68e38a10f52a494648259baa03c403781ad1a8201ec8438001000600f49458ea5059620948d18eaaa10f01bc03d80f1035a421c038800929d5421e02d806f035a03c403d934d24b63a8416b81cd1d5d3b5e91492129cc7033c07095b480df461c0374e39a51a0734a544629819e18a2289c4bb1d7901be0708dd500de539412b8ea504ce3b5c7558e9f0a264f0475a406f9cc63aec6ea805b035a033c070862d0c6618c475e8eb1097601bc74f81d1039607147578ea11d460b5c04480f10f161f7c71c82511f16081c7548e6905160be41888eaa9c73036c06a824f1dae0d540ab8ed51d4901be7318ebb0c5a3af43198eb1097637540378dd5019e038412882151d4a099c75583150a27375475682671d560f741e585131d4501be7588ebd0c2206b419781530f5220ac215842d00de0034008928b05ae0b4471c8eae9cc7375406780e104d609b47528ead1d562e341a683471d3e075c8ce8ea29abf0384129862d1d76357c7588251065e18440d68e6324663754221929f1d7212e47248e9f210e10aa94fc1d303aa072474f81d71d45398e6af80e104a618b475d8eb7019e315c7318eb903a6072474f8ea3234a075a731cd5f1d62038412884b91cc6056c74f4c5783a2315a94ecdd5035a0854752803d253a4a7c75781c703a207347518e9f295203c4979529f843a087c1cb929f1d46070c1c4529f843a3aa416783971baa085494e808b1d4a00f402d81ad01e201c492d87790ef61f1c3fa87cf1d564a7c9668eb91d76074c0eb8e9ea53f06b42df84b91d6207ac31f83bb1e254a76752826b22eb4b3475d4e63835a038412982511abe1844316832f1d623aec0a9843f0f5220ac2154d5190c2209a6a0c4bb097a3ac42928eb892cb354475548c988ca4ba203dc32f019e03841288f8b042a3aa4752808b05a223244b2807b1ba923261978f8b1d520b4404580e104a208547528221003a095c34980cf119201fc7318eb508d2084a464cdd503ae232475d84bb0c663ac2289c1d71d7637540788eaf035a038c06780e100b635041978b8d04a23e2c12b8ead1d4a00740198221043e3aa431986310c5a099c3748eb11d7a3aac25d8edf0eee41ec21e84411d6e3ad428993c12c7210741ef831122ea13aa6a0c1d71d7637540788eaf01c24b3475e82d71a823ac4319825329da3aa45cd808b1d7212f47a24d41835a0b5c25d8d411e8a022c94cc00d1d5210b430894ec904b075c3058eba8fe7495c75041d783ae4b4c75e478d9baa3abc1de82c901e22e3475287f305160a34754821d0511075e9098dd501e2075c75081cf1d724a7475780e101b60354412826b1d4a3ab410a8b8d0f1a53a41a783431d6218e437481271da9209675c84bd104a0cbc9158ea51192312e7c5808b1d5120967578eb901e206b4937880f1aa11e3607881ad019e038422184b9104a0b241678eab1d520a7c18841d7a53a06b46ea808903ae3ac430a84bb08861d8408a826b042a3a920ebc1d90296057c0eb8b9b253a03846ea8115096e3ad4759929907fa038406d8021171a015c8c88c81188618e46254115822a02240d680e10f194a760708dd5017e0b4416b82cb1d523abc755821d03a2073474f8ea123464a66752803d04d64d3494bc32f04a1468e1db922a86ef016c16a8617234620d40028376a4ef01a401080e705ba484a4b2c1c703aa3a8c4b28eb8a4cb0b14930d0591d554976010925d1d5e498471cce391d51497616482d724b9498616282d124bb3aac75e810b098a4bfa91fcf8b1d5148a608191a4a10f421c413445788ae3aea90cc4c11d69484e35a8eaaa38b04048d2c04b2359461e8c68eb4a28710f49b95137837a017419a913524f64a2c3e9800f049544d6004800b27214356308843d086a3ac403092d8a1373af406884bb097a12dc75a8eb11d723acc21a91d70b62469261dc4b71875421e3178152a10b1e44407832f27f1420e0d881b320f33a7c1ab8eaea0d7082c166825d048d41660858eb4a023057474f4279858a0a3413c5007837e06ec0da8e9f1d424fb47514fd1887a03a475a810508aa375484c8eba9f9f1c1c1a886390dd13f2e0088013251a1e941234fb9904e20a4317923d251a3d4600782469e8f018c08180e69e7f110475a85cb1d6d3ba60d982c910693b7e04582cf24f53b7616382cd1d564c1c7544ed784ba3ab41a68ea69dab0feca4f4e9180ce3f8c0388ea5006e08541fd80349d0f149c75b4e85843a0e3410a95509cc7397c00e845100fd397e0828eb49cab11a40414e4f87ba3ab2726c01b238939261a68eac9c7f01dc132826b1d4e38f65c68ea49c733e2c712c3471d59192e045864a9bfb3aa41be8ea09bf749b46f8c6b51d7537be131825b04c23aec7528dd524da3ad26f4c61d097649e43e98427002602826f1c4951f9526ee30b8de31375379e74f85371d71))) (q (ReplayFast.packedGroup 6 0x45a4799832f1bb911a602f808907e706ec98d87b11d310f460148023000a0cdc07381651d5e19047538def1d563ab41a483cb144d0cde19b81651d5e1904753811f1d42048c00283311d6a3af426084c3097e3ac475c85871d6618742b483f308d2375407980f11d563a8c1e892891d6e11043528d2109b23b02234cea11d6a12fc75984c31d7215a42608ebd238a3a8c07a8eab0a8611a432345439d4e3ad42608eb10c3a2ea21f9cdef1d560fc69e78eac866f059475783371d5a0d243f84337866e12fc75a4337823e3a84044896509621904753805f26361ec40878eb31d323ae4125c4c31d69059608f8ea1021e092c1f887b102ca13442658eb91d323aca0b2c3f10f62092c198811f1d420e5c3208ea702460484014802f07e618449eb86231d623aec20283370372259408780310c9605942598565090e3aca202c00504c609947558f471ba90fce357824a87e300c4090812304961de408f8ea1037202244b286411d4e017c198931b0052008c00284b101ce0fc475c87d5072e00bc75a9315020a3aac6ea82610d5e1844889833687e312e475a8eb102164f5cad38fd11d550cc60118029000a03a48eb80e68497047c75086411d4e008c01480051d7a092c07480e71d6a130426184bf1d623ae4759856906610cde8ce8ea8866353846a885ae84973af408f8ea103721904753805f011225946d58dad245246a43c8931b24f648f44309279080a3ac430e8e8b085a10f400983f307e2092c19b833119fe3ab43b18dd511561104221870d1d6e3aec3918af6880b047c7508031004600a400285371d7216bc2b285691d6a3acc9e384050a8548a638281230242542a8d4c121023e12f425d8eb923b63ac28ced5ad05111906724919c8c7318e432086e899a3334475e84bb0c22022438286e90c4e3aec2218de10ec14676017825092cb4674161802f04a246748d48ebd05ae25928ebc4c51d6946a601482c300464674018801b005e4c14281825319a318dc668519d9d4e008c75a8edd85aa3af400284c51db908c60df81bb03823a7c75082311d5d45d625d84b71d6a3ac4759809511513b1e75781bd1d3e06e475081b31d461fc4980834503160e0203dc2d900f536461308d9088d311a408580829c730b7c94947f384b6098c752926d1d751f3e07880728d4b47146ea810b000a3a9c352825d1d5a3a94a6683dd055e0aac9b746a59d4e1844756919f299a0b641458ea9113219d42b6cde31d65159e9918eac87b33aa4103827b85a209ea1d3ceab06ef3aec10fc6b51d79074e082808283a33aec8d48eb4835b0cd42b6824882df48f43b34005800a3ad206ac60b1d4900160028dd508ba001406a8dd482af12e40e98eb081ab033c041400582ae3abc0e381d1039a3a8c74f94a9000a01be317814e800b001475d81571d5e075475c81cd038e3a8c078845b02de3ac40e98ea1011201bc753805f035a1de496a8ea501aa4c6a0e9c4bd096a3af41d38eb281ab01bc75380e1059a0b1c06a416f82ae3abc0e68ea10112071c75180f103aa3ae40e88e9f295201bc75381ad01c212e415888dd249618bc75582cd0ef23aa496a807b1d49055e0028ebb00de3a9c0d680e3019e038416981571d3e072c0e981c51d423ae4751808901e205bc755837707b21f0410f43d980de3a9c02f81ad29b620d475984bd09723af47588455074f0ff41ec437787764f020b7c1571d3e071475180f103a63ae40028ebb00de3a9c0d680e3019e09841de816f043f07ac2de85bf09d6119475b416f82ae3a7c0e28ea301e2072c750808903a63ae40378ea705a6017c0d687c1106a12e43e78eb082af01bc7538335035a054c0378ea7066a0b4c0d680e301c21e9c317880f247a055c12e82611d4a3aac75693d92782467c14f83bb1d463aa41d380f10116083c3b386a50c22466c75e415780de3a9c19a81ad01c257942b3923101e63a9406acea91d5601ee14f93d8800b01bc753826501aa03c475181c50386071c74f8ea11d5e0cd403d8ec70f4e18bc002923d0ef2055c308824881ab1fcc0378ea704ca06b406a8eb10c32110c79982d31d5e087c920807881ab05bc759808d00de3a9c1328e391d721fcc0d680db01aa0ddc75e91751d6e4674038803707ea464438285210c6a468e98286e8a33b02340378ea7035a1dcc3bb87ab1d9a3abc0e881cd1d3e3a84a54959ca2eb01bc75382651c723ae422280790ee61ddc3cf8ecd043e3aba843c26505aa26ea0b7c3fd00de3a9c1328e3901c6475c0b794dc8fe701bc753826501c6033c0608e391d7212d475987f3087a3b5e24a84e68fe7030471c8eb909723ac43f98e638ee601e271cc06f1d4e06b40e981d51d3e57947574d5fa75e121a3f9c79f018201bc75381ad0fe63abc3e78eb903a6579474f47f3838e07440e68ea31d3e52a40a747cf8182031c0378ea7035a038c2cf84b51d660ff43eb81cb29b918a607a80f31d4647146ea421f835a07440e690871d3d075e0798fe282af01dc22181159d6a4644758407b838a070c3f98e9e80df01ec0378dd51c92398a037c11500f6071475180f103a23abc03780cf01c201c43b9877b25221fd40ab82511f16081c10a8ea91d4a1f3c73492e51d55055e724807a822b01ec07080db01aa00f4752821504a60944383835502ae3b5203dc06f1d3e087c75e86291baa) (q (ReplayFast.packedGroup 6 0x28474f89650c3a44dc23b8eaf0cea0b8c754412581ca0cc475c80a11d3e043c05e86291d6a3aac0e882df05b2053475e8ea90f4220dc2d741238c4e3a8c8e28dd5024618440508e9f00ba0cdc16d8eab0c5225941708ea901160b9c75781bd24f649e41e88ea1024e04940a88eb108561c1422183a68c4f0cdc09182e11d52022c4b282db1d5618a40508e9f00ba0b9c75781bd24f649a4087801b029e375486a80808b5f0f4475081511d6215942be88c71d65048e19b82db1d5618a40508e9f05ce3abc0de82e11d52022c09143a78dd2189c75d433786623ae412580a11d3e008c0148eb528063a8c0d883311d720f4475080a11d3e25940879249011a3acc2be918a8497008c014800501d2092c0734331805e0cc4753833705ce4a5c1988ea7066e0b9c0508e9f037e0f447508965021e0e9c945808b06fa3aa21d3c02f074d0cde1988ea7005e0cdc2d786291d560b6c1d3c3a70c22094a2d7ceaf0b5e0544758810f01423a7c19b8f4d0f5220ac93483311d4e06fc1e88ea1024a01744b2802f25163b7c0068ea9085a0b84308945d04b116be0a88eb1021e028474f83371e9a1ea4415926906623a9c0df805d12ca16bc9458edf253116be1e88ea1024e18a475582db209618441d3433786623a9c19780a102a2167c1e88ea1024e00bc3c982548663028474f8331066a18c475743318b5e3aac0a88eb106623af430e833701423a7c0df8965021e0e9c89a928a8c6316bc75581511d620cc475e861d066e001419786311d590cde0508e9f021e0b6416e8ea91d5e0cd419b8f4c8b0f0fc47574331866213661e88ea10062161a198c5af1d560b7c19884d88b5f028474f81bf12ca043c31485af1baa47147519249011618e475446418c3a37bc234463987a23a840508e9f021e0df475783351e9a188e99893f88b5f18a40508e9f037e054475883d11d422594018826108d2187475e84d90b0f023475984cb02e2121a26cc0a11d3e25940df810f249111a6a078f1b08590f4601480230142057c018801b260a3eea1d3c1511d62028474f810f004600a400280e901ce3ad426184bf1d723b2475941518b0e37541e8861102a2028474f89650062008c01483a71d4e0cd475784d9017a06fc0d881b71d723a8c75084cd024a049c1be8e831d523aac1078261048e494c3b98079087a189429284691d7513660508e9f02a20e9c7538ead066a3abc2c38dd509b20f44308832f12ca00142d786231d5618c61e583b88c47028474f85871baa0f443088965021e18a413093651a6516be16e82e31d563aa431482610c950e9e1e88151065e00bc31f8633254a0e9a2c3c3d1086a006c04044d98b0e1364757458787a2054419780a11d3e00bc19a8ea70c7e426c12844d989b2375425883d1004600a40028e5f01ce0bac84d44d989b212c41e88151065e028474f8029005e00142c380d10b5e3aec13682651d564bfc75345af8c663a9c19a82611d5e3aac1f88eb48b0f00141288ea704ca098475d8eab0c5645d475e44d989b2030406283d10c22028474f8965021e01e4946862f1a663a9c31f86331d7a3aec6a0846889b303140508e9f021e4b7a22bceaf29563aa20e8c0a11d3e008c014800503a10f46018921907a210ea0e8d3a102163abc97f83351d4d054690c801b07a23ad40a890491ba905460e88eab00620f44281843b01423a7c08781510a4a3ae40df814d0c5e18a430880a11d3e25948328ea70c7218fc0928ebd1d4212f4698415183a23aac314803107a210ec30889651d6e0544317877920ca3a9c3198ebb088a42621e8c44b1d6905460508e9f021e05420e8c0a11d3e043c01881d105be0b6c16e82d91d7a3a9c7578ea91d6a115c22a8ebb0c2e0f4222bc43b0c220f46acb83378f4a1d9a0e8c029000a05964548eb482472594087802f25160cbc12a40a182ca028475e82e5023e0bac09140a182ca0284755811f05ba0b64091c121071102860918121005e028475381d11d6218e40ac825483a30284753862903a23754017812102460cdc756811f1d4204840918965005e0d346688254866f09b475d8ead069a09543188ff083a3059406893b6814337bc31483d102ca039408f8ea1011200c40e88eb9097a02846ea83371d621364308861708ae10ea26cc3371d6218a406889e31d4a1ad422b931e866f18a430e89e31d4a37ec75a40a187a2017c08f8ea10112259493d92790f2248f419b8eb10c3a5704050433787a2047c750808912ca05940728123024200c419b843d0c4a3aec2958469888a3ada19bc789210e18449df8eba83a346a4314801b066e375435a81d0866f0f4402f811f1d4202244b2927b0a6e3ac419b8de887a3059407280d1023e3a844b28023005202f40dd81af03723ae47518eaf2372471474182e71d7a37547558ea704c214dc7588971066f110474341658052008c002833701ce150c1e88ebd2352047c75081af02ca3acc0148023000a0cdc07380e90c823a9c02f808912ca043c018931b0f62357a1f9c565090d05961e88ebd096e00a40118005066e039c07486411d4e017c08f8ea1011204844b2810f02ca3ac48ed83f31d7105961e88ebd0c823a9c30e816487a30cdc356416587a200a40118005066e039c07481651d5e1904753811f1d42259408784b308d23ae426c81af0a8752c475144d98112) (ReplayFast.packedGroup 6 0x461c6ea80a1000a4bfc25884391d623ad425f84c324ba3acc75c81d324563a94318815d02a5074e8c38dd507de074c413880d011a110c16d832f09a21d8407881531d460d5c17192b282cb0084002862b1d4e125c16d94e91d4a159c31881648acf461c6ea80a101e2054c2b38ea28c73486c1294631a30e3754221803d09625012315c5af1d7a00848c38dd5000a0b54125930301ce3aa40d6911324a61dcc3158eb10976189a315d143230e01e46ea424b85aa00848c38dd5000a0394258824b0c4e05960b28eb08c4f110c3ad424ba30e3754050800502a6092c414923d273205722d7c0210b5d176e8c38dd504ca09ac75394e91d4916be00281231d69161e165927a8afb012c9ca44d9836a3a8a26bd00709a306fc0e09078892f001482c92fe88ef3ab423b8eab059e022c078832f069a3a7c75a8f4502160b6c00284b122ea4bfc0a58ebc88ef0b3c139808b210603c4033805b01420bb423b826d04ce3aec7529085042a12c402b8c811bda3acc2598eb088ef3aac7128eaf08ee02449904477a1060cbc31480a1063a4fe4405880f0eee49bc748835b1d3d101601e80e90f9e01d47518267020e3aaa201c2610c524d821e8ce9f037a1f5a1bdc4411d6213049df4157807a0b2c314897100ea3a9c3b9806725220014165949912e23aa46cd8ea682a305440828dd506f63aac75d84c502ae3a9c13082c70c520f44308860b1d4a082412392530ee63f8a1e8c151098a4cd20abc0d1248505462628ebb000a11dc1bd8eab058e3aec2018ead07a23a8c31484c502ae3adc232872309d619bc2e586110c563ae47588151036a11a20abcebb06f63aac2018e551baa0f447518629098a101403c87790f8e116c31484c5000a13ac4a989510b7a039c1758eaf0366055a201c4c5000a100c75382610fe637521e8c4c5000a47140848dd507a2098423bcea708070ba4316958e87a311fc75b8629098a0f4423b8ea90ee6100c75382e9248511fe08484c5119111de8e28dd5098a101403a842b807a0352202c4411d6218ac9df44038142494c88992310c220cbc0d18e9f066a4df475743d1a38a37540028d1900d2016475880792616365c2b643a787ea32621bdcebb098a042c16f845b09ce0cdc756810b27823de43488310866f139c2c984ea86630cbc1ab93c105c73abc1dd92c882a73a7c01086291d563ad4002806b035a22a47588443018202f405f81531d724c5426180671d4e101430c8fcb1f72109a0a9ce9f004218a47558eb5000a01ac0d688a91d62110c06080bd02a6092c21580670c323a9a0a9c443104e20ac317877d02a60ac419780031c7d06b66ea86291d560b7c16d82d91d7a3a9c754861704ca444c3ec882b035a3ac42218e8a835b37543148eab05b63a9c13282df1d7a185c16c8ea922261f5440682dd1d5e06b4050800502ba14dc19792e71d7106b674f86291d560b6c75382dd1d5e099416f8ebd0c2e02f40d6424b800a03a475a80210c523aac71c8ebd1152039c75884bf03a60fbc759423d9042365a0e9c443292d07460da94da82df115475d8021000a22a49094157877a07aa0a8c4b91d6211540ab4125818e3ae425c8eb1096a3acc0928453092a138a092cea31d6e16fc5304123821638e2063cea31baa048c0928eab0b0e01a475884b31d66030406380671d4e3ab406e80cd09620cd487b8ea506223a341578f81232e125c27441238296001409182df2629052e050802b003200b404a80211d663aec2598eb10c561154ad4412581820314050806700d23a9c75888a7106609842598059065e3abc75980791c521de41dd81250f8e52a475081eb0b7a05ba091cea31baa3aac09180c1018a12c40a88ea702963abc1de81d1065e074c2de85cb1f6a07ac35780030f8a18fc31687771d623eb43e741d3865e3a8c6ea8123018a12c400285bb03a61594a548ea103324b2a0e8cdd502461e320a5cea31baa05447538123029607440e9c23d1d6612cc758863f1736094a0e8d4a902de3a820a5c14b096200142e584d7273618fc31e8eb109663acc201854082a3048c06080c5018e229c419832f1d5e38a41dd815129523a840b785bd03d64e6c3e3861120c905be06287970aca06640a741518962001407380a106f6049475984b31d6214bc9eb95a0824b08f466785da82470ba41758ea710663aba050c0050052008c01880a11d3e054475883d11d42048c25884bb097212cc75e8eb91d663ad42be847f231e08f475184d709b60ba416f82eb1d4e3aac75781d310663752091c3d11d42028474f8965021e008c014800506623ae409281231d7a136426880e71d6a52c49928ea30b9a3aaa091c3311d7204941e88ea10046048c75593251d69048e0a88eb102463a9c30e83311d72049412580a11d3e259401180291bde11a40d88ea328063ad2092c1231d4e054475880a11d3e2594092816f066e3af430e91371d5e0b741718eab1d5237bc8898eb50fb220aca70918b1d6505be07281231d4e0cc475c81511d62028474f810f017a18a475a8eab03a20b7c16c814d1d7a3aa43d3861d02dd0cde0918ea701423a7c4b2810f05d60b947578ea9037a0cd4987412582463a9c1988eb907a23a840508e9f12ca043c2be8eb3011a049419b8ebd05d63abc0de92f4866f04941e88ea106623ae42be8eb30aca048c75381511d62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x461c6ea82610c52052c757815728f610f422a8ebb07a226ec29b81c11d71055e0038eb10c2210d403c80071d6201d475e814b1d5e035475382c7230e37541308629226e3a7c29585371d6e3ae40e081571d7611144dd415782963abc0038eb101aa01d431480791d4e0b1c89b8e9f0a660ff4260862502a70284002815d068a3ab20a5c0071d621304002927703a63aea06ac0071d623ad48c88005000e3ac403480d51d7a12dc759909b24d503560a98eb900ea01e475382c70c52461c6ea826101aa0f4475780071d6201a40a591b882a701d403c8ea7058e18a48c38dd504c203541e88eaf000e3ac40348005097a12d475a8ebd1d660bac93540d5800e3ac403491871baa01d403c8ea704c20284002815d065e14cc29585371d6e3ae425e84b51d6a3af4759815102960ff4935844505ca3aa491892530ee6364401b8c4326be4642003c0d5018a001a06ac0a1000a054c1979011000e054c06a8eaf230e375403a80791d4e09841638eb5022a18a43ad8005037e06c475c8ea31d5a3cfcb0841539d6a461c6ea80750c5201e475382c704c2045431381511d7a3aec69b8eb3097e074a08ac61d02a5001e08a806502ae12cc25c8eb3000e3ae20abceb500ea01e475382c7230e3754130862908d219040a9c61902a23af2003ceb50986461c6ea800524d6001c21e8f3f092a1392003ceb500ea01e475382c7230e3754130862912e23af40a882e50c323aa488987d924a620ac3b98429000e364208aceb500ea01e475382c7230e375413086291d3e3ab408a861102a63af40a880210886189c25c8eb9018e174c0ab8eaf23720f34b12415784c20cd412487d524a618bc3b99597000636420a9c07500f23a9c163862902a5045603a80791d4e0b1c31481151d7a054e25d8640822b3ad403a80791d4e0b1c8c38dd504c218a40a886190886233475987c91d52444c9298e6281ab06f40b240799d6a01e403a80d505d23af435a845b1d75035603c82e91d7a01d46f8807905c23aa41748ebd00ea03547588633278e51ec2008eb30cea04544628cb311b23ab208acea905da461c6ea8ea5056e099c08a40d58ada01e41708ea905d23af433a82e71d5e039403a862905da461c6ea80d50c163a943ee8157077a06b475140d5a30e375413380d4822b0a345ac407980ce01d431491871baa016c0028eb524d63acc04681151d6201e425983ef04da099c0a88ea51d5a3af4a729259171a0d3416586111d5e3a7c0de9612822b3ad403380050982039c01680211d7618cc22a93c680f33ad40338005022a3ae42618d9b01ce3aa4010815100f1045675a8075230e37540508005022a110c0a88ebd02a60b2c1f784b3011a18a48c38dd500b649ec93c842d059618a48c38dd500b650343b9861129ca3f8c75241158966023475a806700ea18a48c38dd5022a054475e82cb09ae1d8470c8611007a5394752415389a206fc808411580ea461c6ea80050042039c2628ebd0c2a0b2c11888cc80eb01d475a407b866a404203ccebd0cea257a03aceab000a01d475d807b0982054c753811500d24c0c754820f08aa13ac19b8d5d00f20c541878e8105ba0a2c75781950fa21f7c7344195861e461c6ea906b0ece3a9419782ab1d5a41041b6415385b618ccac7411580ea3aec03d84c108aa0cdc08a8d5c80f701d475d807b1d6a054c22d84e7066e0456251811482a7054c03a8ebb1d6a01ec0ca8eb303a7116c76b41959d6201d475a81511d7a12ec03d8079230e37541f7819501e23a8c0d6842710461f7c18a830f05b20a2c754820f04f506b68c38dd5087a110427585dd1d6d065604680751d6a054475e82d51d6212ec8c38dd500b60fc418a830f1d5a0b641458ec71d521e4433a820f26b505961978de11d3d054e9578ea680f73ac4072807b062a01d40a98ea71d6a461c6ea8e4f1d4603c425880e501be036402d800502a24c5425f8edd1d7a3ae475981b5011a49ca0a9d2fb0e821cf403a8ebb1d6a054c7c5922b057d054e050800508b612842719145226501ee072807b062203948c38dd502a60c5415182af1d523a9412e8ea71d5a467c1e58ea31d5e11dc74292a482a7039408a831480f73ac403d8eb4822b3de4756407b80ea01e425880e501be036475d91871baa00140a89315097e3af41888eb91d6610ac14581151d4e054c752807b1d5219d444c4153ab56065491a411587de461c6ea842d1046209c3ef862f101a054c19784d1022a4b2c74f4153a54a3e2c1ec411589a20cc41ab82d71d5d01e603c8ea70c22054c3d18ebd0c3a04520a9c0791d4e184403a8ebb02a64ecc1888ebd01ca18749df8eb082a701e4753807506123ad43088ebb000a054475e861d1d6213044548455005a10ea03cc61105b653a4a768eb527820c441c8955080eb461c6ea802100f218442ed81531d4e125ca7485671d4a00f490c8eb10c2a110c75e807509961dcc11e8eb282a701e401080050c2e186475e8eb105be0aea03ccead00f2054c06e92c082a7461c6ea80671d4e099403281531d5e0b4c1e840798042461c6ea80a100f209941358ea71d4a3ab49158215069e0d0c76a40798b5e3af4010864f230e3754002816503a63a9c323824b2606039c75481ad05ba022c8898eaf0fa6494c3b98079230e37542228eb70a4a35047668eb883a705942d78ebd0042) (ReplayFast.packedGroup 6 0xd2602a851923c2051219bc36106c60b9c31c43358d0e1f32198c6ed28850bae904833a85c7486c61f42e18dee0b3637592a2858f078c3b642bb85760b3416342d58e5a27da166c66d14dd0b1e2de85aa8577152453842af8d2e55e2155c46509c50a563168f0e84ff2894ab68159298509ee04b828f193909e6017803324163432125ca4915b604cc546424981f602e2123c7552b19091625c85bf084a213c2a840c190461dd421280c100e508f602d83a88463047481e421f8232070c0b9420f81f6013405a41eb9a921a2c60b41d383a607ac717825d206d07ae133825b1c59074e8188e2b04c240ba0d6c5371c15066e0248080832b1bbc8c4416f82de434c850825d1d3905be49a8e5d04d641da0b2d133291a0eac08f94ed06cd055e3798aea82a7181435d4151878e46020a7cefb0701052e018801f027d04968c18ada800f001c7848ef1051a3c0208ac7370e7e0f9206ac75507265142063c7030ea6580c908928306c20f940cd8c38818b1a4427340c3852a4d0c19340a18d02523a03dc6950ca61ae203cd1bf0ae901be1c793d2807b1cc43768bf480271a4460d400f8dca1b741af400d923e31f2005c0f50b0d00261c983e8800f001c86d82912119001e149828f20fd001639c8c9e800703f415094c88003000c19780091d4e00040039265247d000e0028e9f230e375401e8001000e03a40068eab021a0b2c16282c900063af47548eaf1d620544221909906fa1dcc9b18ea080133ab40038001058e3aac1698eaf0796289c0028e9f230e375400380e900123a9496a87730f3e000406188da801300041698eaf058e3aac1e582cd00263aa2001c00105923abc1628ea905963af41638ea71c4a45ba000c007000652c40004003801a3aac8c38dd504c2002475340018002461c0068007021a002c7598ea300f23ac40028e9f01a237540078ea700061dcc3cf925300de13840b781251d7901bea3d86111ea2053a005c0051d3e461c25b84b50015000e751800f1d4e001474f91871baa0034003810d1d56000403c8eb101d201c400191910c2201bc832400f80f6001c0688e3d230e37540068eab000e03a47f18773252202840078ea881430034755807b000201e4758915d22de18cc1bb4009801a3aac00091871baa00246ef407b80020cbc03d8ea7000a3a7c00391871baa3ad4a58810b1d46229c755407b865e03140028e9f000e03a48c38dd500f63a9475a810b1d5656cc7f1407b800e034403c8eb12b4a3aec10a8253001a3aac31f821e80f3001474f8007230e12ec25c8eb52962002e75e80c71d71002610a800701a2461c6ea8253001a3aac1368ebb2b4a18b42898eb0800300040048ea70016389400391871baa48b4752826724c1002e0028e9f0016052c01ed4b1000d003e1058278801700040048ea7001e001474f800701d2461c6ea805b24b6000c01e928b1d4a0cbc03d40098002001474f8007001e00240d885428013002475580051d3e461c46e8dd480130024000800b001f022c0448dfc8017001474f8007020e3a8c0d880e9230e375402d88a28013001c8c380791ba9000600392610012461c6ea800104ce098406a8ea5042a3a9a000c00701d2461c6ea805b000a3a7c75781bd000249ec3e9926900163a9c19a8115001e565a005c009230e3754005803d1d4a01ee10a800701a20942005c0051d3e3abc0de91871baa016c00380e924b600060048eaf000a3a7c00380d1011600040058ea900f63a9410b80d501421dcc9298115171a3a9a08ac3350489035600380d1230e375413082511d4d028600380e9230e01c46ea407b8012001474f8eaf230e3754133807b1d4e0cd44a6407b98960026757800724c201ec004832f000a3a7c0de800729623a8c311814c80f70cbc00380e9230e375402d8eb52962042c7518d4f1d5501e6130926080eb15741b94013853e0c3a006d059000d00160039059000a3ac42958eb71d5601d475382c7230e3754130800701d2004c2228eb51d7600341bd87c70c2234ca009d1871baa3aac03a8ea708061f1475a800d800a3ac429b8eb90a563adc755800701d2042475181b50b7e07ac75683bb077a3abc1a48a26800b3aac03a8ea7058e461c6ea8261000a1dcc4109253001a3ad408a8247002610a2006c0050ee63aac03a8ea7058e461c6ea84411d6a3adc08a8527001a3ae2002c0a1000a05748c38dd51d5601d47538007019a032c050870900f23ae429885271d6e11042028ea502a6086c76a4079858e461c6ea8261000e12e403c81b50a8501e600380e908d2045475a407581420014724815c801b12e4410800701d2461c6ea805b085a0034a5884d91069001e75a80d5000e3ac4034807500f23a9c16391871baa09843148005098201ec0a8802101ce0b94754815702ca192a0abc07b000e3ac403484c1000a054401080e705d6055a03dc0071d62059403d414b83623a8a03dc14b1d663af40038eb109820014034807b02ae52ac754867500f23a9c1078075058e461c6ea826122261f443ef827e80f7052c759808d000e3ac426080d500d201d403c8ea7058e461c6ea82610c5200140ca864b00f6115a0cac0071d620596308919080f7035403a80791d4e0b1c8c38dd504c218a4050800522d20cbc03d41579d5e06f40e08de682973af406a80071d6201d403c8ea7058e)) (q (ReplayFast.packedGroup 6 0x52cc495859f202e150c48d405992ce016447f960706e5259e47f8d1912cd260e1c78faa91971944465497b8d1e45ea4b8c5b12af9150e0348065296639bc2cf854292cf0dcc02c494f8d1e4662465c6f50d021a5426a4711872a02c434882c08d470e543478bee817b02f40394075a7261e3202cc0591212104447f405991fe10f402c8075129e247c48a892502aa1a8c2cf87110de624aa388c71111564594465892a8d4701a4032894b0a8a23dc27f86a3121d253e2ac89669197019c03288cb1c6a0e5c4a7496780d2019c0328925296639bc2cf892b0a86246c3289645072e0e6c4a7c35d11ed252e034806700ca187ca2f42f58a322fc202cc06700ca016430f8d6b26a101664a780dd01b60ee44a5807501be03345f183150d5e413c1cd805905e9253e896894b81ba033418a807501b6019c03283b912ce253c33580dd01be1abc066831512e2267c4a586992bee43ba4b8c075129e19ac06e80db0772037c35780cd062a10f41cd82f492cf26b44b383011fbd0bd6034806700c6439488691071ce642bc18082f5060a25c24a7c98301ba036c1dc807500b201a4033899b139a0e6c5f18d211c1e271a03ac9b100ea253c1c489be929f34dc4dc807501ba0334033806500c6253c18a89f717ee22b445582290ff245944bd899906ba0e5c7c189c092f745044bd4d378cd201d406e80cd00ce018c4a7831512b534ce033806317ed3486033806522fd341634086950d7101d64e08d211a0a01d44d84d0580d20194a598e6f0b3e57b46828d829a4326c42ac8d209a63099c72c4d21936201a403294b31cde167c68289bf1a3319b46944d058a86405c4dc454380d2019c704901f0c9e150a681c1f3179933a602a8d6c816f1b9437086e70c9202dc4da46bd9b8651ca194c6bd06521b4c36c8fe891070d3c44186ba99bb2fb428a8052932317f410a860e92df25bc4c8417782ee05ec0bc8f5a82ef00040bb8ee499b702447b5496f92de05f40bb8ed099a71d542f3428d851a3baa668c41d0d1a58ba231c463033532fe043808d1db11dc634b877099730e341c04c3f8e12150473786e71705308e7948fa327fe41825c1ccb319d1178637485058a0e141401a446388c6178231bcb5b05fa2e0a2f0c5e10092032c8d645e18bc20ba45c6821500c6558c61f86371841178610a80631972178412980d70c0e308a65cc8c508a2181c1094c9f87ee103c24045e188a2178264cd3c101ca2e6a469c5890ea213fc38085b111a614fa63ec5ed0392178a625c4ab2811195e37a8656987714640a14c398ed2334c0384c1b8dde04cc77743898cda260a0a7c14f071130361c5838091bb23748da4c09a0c616fc8a54bf589fe14fa5efd14d0d6a43ea038c03b01e201c25d4c30f21d10b1604582c524f52e6e08584ea87b30aec60443d187b20f4246bc8d71f052dbe34388bc85d70bac1e04b59aa2a5472513ca83151615245434a2587ea31423f7c2cb1e1a1fba507c6eb1eb928361fa8c7693ef1bd432c870e938b078caff49bb8cd258ba4c4d09321d6096c85b49658be210824afc79f0b91254e2da85e692a31a047ac42b784a653b416d82b6926b199c69449038d2e1a047a141298dca04a246ecc771cdd236e34091fe91a7179c0e28898919b332cab148c999c20b9c30f48a981ae310c45448c7811215a425a80c891531c2492a8a32914f03ac9cb48a395ae04cc5444899a19e07ec2f348618cba3c1a427cadf149a04cc54848338e8e4a02414c6990a2520463728336901b1bb43778b6490171a0469f47f39f7a2aaa3f8c681168d1f7e227860e85a71a0454742cf85a60b3c85147dd8bb62bba3ecd0dd1fe9111e32e84468c5706bc31547d78d1226a2313c1c10c4d059619081648fab06bc6e347d3872636d23e8c68113891f3604591548f9303b47d245b38b1216ca352c02f0d491e961c98d028f4706e466d479784c25362229c4b32c1d0ea622983a888af1d5422b479382164ed23c6c0eb1fb11e2601c88d2893312fc24c476d89964bb23b4c1771b29190e01686428ecf162ca1c420f832e083a10fc187043d1d8e07f91c08ec31cb4884475b8e5a4d5a36dc6ed0db51d2e1c78cb88dbf1bbc606450d8d1214321fec3fd1f991af637690be843b087448146a580362f7a33ac3911a09192e02f8c3a8c87006466e46418b2628321d4c4c1075118f607d94088c631bac3778c7a8c5b112c9c5405380a64832315c0ed242d0d6e16d94ca84b300c4019835b02ba038421b825886b70d541ad83fe8c530a3c813462785ae4b22311c1cd29550f261e483d30e850b96172941a8c3f1b7c408460585ce095a2edd057156516be0f182428b5723b401345878d323d0a2b7c25329d217f4307456d8dfe3facadd962f05d22e322b3c7eb0539150e3498b6e8343078c0d045138d0e1ae2270c5f92b764be432144d9849e089a26bc7550b2a0e4ca4380d489ab52ec38744d18b2a47e2258c4f12a3a15bc0958988892f1da4a924477872a02c4234ccbf058111963a591e70d79115e2ca861e88731bfc3338724877f1acc1df442b8d2250c2214c689113d109e3339602852f1a2414b4405a19e139c2f144038d02283a1f8c1330a210f6634b86991b390f466d086951b450ef626284ea87531774938437b8bc6464c2f34377820e080a1b6c541022e2ae21a7c65509a9) (q (ReplayFast.packedGroup 6 0x314e21a8ccb0bf2314c2e84a1f9e823b4c50f90089c1f13c4a8f4e0b8e5e284c2a58d98998f331c2a58cb49c13140455c4dfd872607b462b83e899ab1cb43978cd48ba31c14aab4185830a1742053c39502d21d2c0d491cf034a029c2ef83d52b46243a6fdc13325792e2618d830c830b193c0c285f90042106c2058b8897e737ec5f5868317e537ee342868b1a2131be73c8443221d2e26637858290870dbc2a984d6830b17e40c2864f284e197424b8e5b045216cc375865f16e22e3c8069140830b061432e865f171106160c288430cba37f42d984970dd6220440a8a9716a62a9c17e8a11158d31660288cce8d9b37ec3664843830a15346fe864f18b2210c705942722363822705c54d092e1bac8df48438b66210a704d62f0cfe1cdc2a684970a8e1bac39a889f1002211c84f812b004e37de2688c49199d31660c285b30c9e509c2a686eb18b208a46fb8dfd8d021a245f94df7892e306c39a946b163931662a684970dd658bc33f8735113e20044238741213d06166fe82290b6619746fb8e09151e316434281849c1308a42d9905d108537f6327962f0cfe197424b86cc9bf71b442854df797a641745e14df183ee009a6f7c4230c8937a6205894a9bcf0e54a3c4db5a9da36d2405c687101532ce01a89c7196537863288d6c961b197c5864ddf8a062e7a6eec5950eaa47b26eac31d25b534ce9f0907d1a6535b634086871aa516ce32f8d6d1ba912062ac93e10b6612026b6c0211ada104c20389330bf21c1c010864f086a2e0c12795ba9adb197452c4ced806633b25d8c65f0ca235b45d84dd58ca2298a6e3c607170533b60188cec9b6b094c16d82b8961b19445868bb09b5b034407284e88ba319742e84151990e05426d5d3eb0779368e32c8af89b4315643544d9d973e04fa6cdca1b0d0a4aa2676c02112292e7e3848cec96d729240f18aec961b2dac5869131173d365649995869b231b9404c860e9b1317ec46e4d359a6a260a6c1c5890e8535b62a58b9e9ad7338431c4151863a0eac01381509abf0c741d58151a266523480081509abb13e43744d5189f627326a7c3b5076e039a45dc38d057d0d7e1ae835f0a5622ea6a0c54d150531ae371853318d534de0ea80e6987f228461f80e69a6b498cae94be382b22f8a699c5b123d534861278c6a84871adc1214d19872e09cc65c4d178e5a487a1d9c3b301cd33764998b8299b714042394cc585da35ba646c36f224d320634b851286f7164427b92950aa60dea634c0b10b36069a004c75503ee002226bc1f72a46135c22b402380465912633d00106cd07ee06980e303f5150e1ca854298874c9c15c48db8636236a3a0c741147d30fe0fc85ec817303f405c400d801a33725ffc00d19b52f8e0068c3e8bc300342f04505801a14125c1c00d17052e2e00691a280a70034029435b801a0d6a454c00d1151233600688cc8c47003431144d7801a135a13cc00d04f108c60068230884700342114473801a11ca13fc00d04fd2d5e0068ed4946700347704123801a048a514c00d14652866006920493ef003490149cd801a319a4e3c00d27c9239600688e4938300347e149bf801a3f1a4dcc00d1fdd26c60068b56935b003468b474b801a1d2a4cfc00d18d1266e0068c8093330034646494b801a2ffa499c00d188524ae0069304924b00349ed491f801a482a48ac00d2ac5243e006957a9213003498148ff801a532a47bc00d295523ce0068e8291cf0034a1648e1801a46e2468c00d2741039e00680e6914300348b64035801a00d227dc00d09f51f5e44288768e8304cc541433583c60cd2366d1bb0d9a4e9a2aac69120a90a5e3f582968a871a4405882be89fb048491c44ed8a963c1a24ec6f50599125e397872d1a690f7e1c78d8914510f4e0b68384879f19bc30743cd871e51821d0c6030dd108fe0f18abe82ab0c0424b40df9e6e23443eb40dd8742144a06dc2850b3602c41fc800d071e1d2c01a837d198903360068e0528960a142824069820e3caa033c24f14310196801865d2972144a02cc10b25fd003600680590ea6520c47f400d801a239a012c755072649f2006c00d11fd008e2cf8456801b00942a1891f122a10f41b789250aaa0034484890f02aa21ac49540178d0e207a006c555001a150c011858f002d00962a1891f001a1d0439c891500b215544798909124a152c89788e10b1e243c39884f1004a0f9c1cb806511ee13f445088ab0bde200ca6b95cf0cd23822032c0df01b616ec4a54025922a037c06d81d900ca23dc2dd802480cb152c24e84fc801b104400640639cae391412d8e6a802f2454af68547124a5644484806321ea24ca006c543002e00342a388e1124a2424031d12f11e5005e00b81d90a86245449289091256018c2cf85a11c42243a031c6f309d9009602c806900ce01944a5870928be0f3411f402380d2019487140178a86245421e8023002e00940a28925121223dc0aa892b09fa22b442a8059072606940af8b8b2ba6243a012c0590726005c01181450356247c0128063054a5232031c059072606ac03193ab07560022031c05900ce019403183df07a60d72031c05900ce019469983cf2ba9009600b891f01ba0334034806700ca018c0128311046e1ac44cc83670dce117c2a04999875601624b3cf6f1bee09747b2491b8dee35ba2a1c559124a) (ReplayFast.packedGroup 6 0x4fc94a43db8d1e0b02124c4110b2228443aa824906b70e44a3c42499c12151c385836f0b2228443aa825104923e04a7c92fd1d4a10142f68c7d03f20f6c1ad88ff135a242404187430586384c3048f11212a1d6412f8cad0f96437a7c0ce0914221d542a3859104921c2c1b78cff04a23e04788909521da39f4149826714a13e7677c8a689f071a3c72b4e0984a21c2c1b78e09142216447c0c609048d3dbe77a8f069ed73a94a934f658d021a1c688854f1a99303e3408bfd8d0e2b425fccc5f0a9e3132189c31311012f16375888118fe1cbc6ad4b39908a20f4375888118fe1b442858c0f167215846a143f197f21a1c3448b1507e22f125f5c6870d122ff45f546cd969e1b325d7c70513812d1683a8bae8d9b1b345a24cf38a162fe463f8cf29ebb152c5794c43a9da09346214f5198ce56b27a6c713115a211444285111da2202c33c88c11af133ce679915f181d3d1e57c865715f93d163348e290d51368e6d18af8909753b44254da38dea368a5a8cb51158d2fce5f9854d17f13d063aa8d829e7f307c1e5838089031d542404f338d02430a6d1cda305993cb613290aa9d5b1a04a124be789c63ab231bcbe70c6d127624e8f06844308844e380d704a53cae4e385e0893b12740924dad8126023c06580d720151f866d693c0849309243f085ec9e53012c8d78fb09e372ba42388ad29e1f458c800853e85470a8c0044f0195de2bb47808a9e9e130dd4729825b1ccd2f9e1808be693c3278414e4cc79e0e331c16647d788e21f5a5f3c2f917cd1f5e72187d7069d3c0687e927f069d0b1e18082c69df7238c7348a4081bb03742e34b4f8d121a1c5a747958be21a543ca446f8d1211ba778c6811dd71a545dc4ee9819601fa118c0350462045c29f4ee598023c1a770c49d1df22be2431c86311793b7663f93871db31bd457c4cc78dea1bdc6634d3b8a9e2bca4cbc99719e934e669d886b1a712ff62a78bfc8513038414481cc9daf506c1c083b9039b0e040e683869dab2bec34b8afe9d83196c55a4eb39d8229322f3ceb30bcd3b4e2808f2c9da33b4434b8fd498df118c6374ed19f3a35e2766c72d25a13b263448c0e9d8f480415c4ec195e2078c55a4ebd8ea21ca211fc23f154d2dae5b58ab09c171cb4705443381ce2284219846a87ff0ffc2a04ebb8a660d8a75cd37506713ade2da85e49d5331dc21d8ea90a7d02de21b80b69d6b042c759c4c309cd3ac63538eaf840a05ba711c1cf0a79318e04d8c6292df25bc7114eada70a0ce2294c5290c913aae1208a4899b716b466d80349be737cc12d8df49d53038c9224ea794ce153c5304a1f9d4e29924b7c96f04ba287a753ca6114b6297c4eb8a689caf16448e44e479c8e185c30c91169c8f42c430a90bc802f293400b8a409a6334c4afa8e4704c2422a698d0ab1a6241ca5d2ce57088243022bbc5770dd12d1663f8ba48c8f36ac323429f853e2d125cdc4c117353a9608593de98df31bc8914bdf97be452a751cb9908e22eb2750c6672aa93a7e93a86c09d33445c85e861922553a462ac8d329d1b163ca3c4d95938e3652745d27f0e1d12b627c84ad07ee1612743c6f315253a1638895650026085c049805707ee1d2a741c68719553a061808dae9ce7325c2a78ca69cdf024c047950e9cd7284c1664e698d0e144c2e385c10d823c3416581b52499398e3ab842a9cbf024c04782be96cb19a45b24e5d8be21a7c2104e5590162202722c66f199531d6397934495431cbc34082cc895b13e463a84ac942339145508e4504a21bdc559870f115622dc8b2881d15fa40ec50886b31df139161288e450d02393e77c8aa49c933be465d4e4584a238fe397868105c134b6543854b151508e627d86e71a5a0a1411c9043197138f63758e3b8d02355271cc5f90b0538bea4580698e2201a42a14e2d8eae25ea712c6a51c3305b40c94e098aa6449a6f0c72f05c136264cd80129a5b13ec14295ae9a0717e46c44cbf8dde481a066d547019932261c88d0291a7156c469462981d618a213cc02b04f1195e34086568cb31a0432c491f8812247a3d7c6690f5d174633485d089a31d5426840678c02019a1e6c58f07991a9601886a498a7022465f4bb98e5e5422063c369018d2ec602d925a936333f44d8423d81e608f250cc08f1431058e0dd81628adb199c2b6456f85b615ba03dc68100f509ee176827a973b03d4774419d81f6067232cc6591df127de71d89f693734eec4dc4b91955615345534b798d1a183a28ac6e907f6145468e4b518a9a2b82516c72f15f9194601884371c11094651686510cbe2d442d98b7904a206142d9864f17212d460c28b510c9e28b42d982511723314c0134b658ba2309c3d74b51830a194432f8a2d17721cbc2088b50945b197c32881850c9e28b45314b518dee06145a8840f1bc12d465d893a6961b1cdc39d82b8945b15643d784351c524fac5164b0b9a5a116422b4b078cbe294a239c285044d09460c2841104a211cc128865f16d2152c5b24473951e197c2d98e2516bd0946128840f03090946586865f030a16cc010864f172e295418d8e1918a610d43d785d1082602dc1748251005e11cc27f8b07173a2c2c644830c960f1bac2a58b0716a22e4426995709c33386424f4e2b953e152c54d4e298f5e174417492149c4b1bdc8f94e198e5a1cbc509949d1b31)))) (q (q (ReplayFast.packedGroup 6 0x332c4e3894b014f04ec0534491804601942cc847182da12b2201c0651422008c3858842804713b437b85050806152c2a684ed00ca2844011868f0dee54946ee88ad110a215441e817504a21c2c2e189bb1a2a2fec7b28d1f1a1e11c434b88c11b5e12446b987a328a5170e0328a1100461a3c6ee84030a963c02282c80b09a63d52201c4ed00ca2844011868f0dee3774128870d115a20f43478065072a100c40587ef1a72350a201c2510e1a22b444288450d1e01941ca850b244a1b542828d471a96100c87f87d08a0b0f0c5c044ed804601942768a110b1e1a3c3d283951d1a08040b681411a1a33a428289b089db01942c7849f8d1e47245084023888e1bdca958065004e284424f854709a2123422b85c32a460e4c60084470dee094438788ab100613b46b782ed00120e5c1d694d70046367c4f48c0508e230a224fc06514221234600844704a22f4c3c3849e89db305435e8c18891b009c0fb8595072638920a0c58f0d4a05040b68413080e245406689f712560a140ea83ad07c10fc60998313ab023c5c38641dd8da23c1a032c06504a20c4c0ee83f119aa0784508825109da1f2c5af8c2f151e09443e5848d1782358461e448d87221a3c7a08c3309e211c424688c3186d123634789bb091a30b23e5c133141d13b666a81e104a21bac5938b19163e2c0c2768b13113e0b3411792ee89db28441c8868f1e822c84278847109da230c59244ed8d1e26ec58e848d8a9a12320eec31303c20194128870b0dd6077465b872f1e86331c78386930f5e300a0f0c6811d0507760ee831304a2078461a8ef509d907860999131141e1cbc66441dd862628441288b27163e2c8c340854b0e26078440f88ad07221a3c176883d03b90c4e03282510dd61bdc38788af0626202c509889e8627094437b870f115a1fe4223898d067e111c12886f70e1e22b43fc898d115e1bac18993b1161d0c4e22382510dee1c3c45687f9131a28441898755115e0c6c37590450f962c5c1c8868f1b0641d459d47cb84a2378235ec7550e161a5c1b78d668627094437b80650626202c735431384a21bdc38788ad0ff2111c4c68313067f1a043438b328627111c12886f70e1e22b43fc898d11661dac43a831b06262c145999045069e2c54598868f13762cb4819869716690c4e22382510dee1c3c45687f9131a0c6c4558803067e22d443788b30ed622bc50883bb0dd64ec459f893d0625111e547868104a21bdc77a82cc87e3328c3438e488627152c73442498e2622b442283f1167101962088064847b1a1c36041e198021bac38988ad03c208f45b88bdb197e2f5211ecbc118ea2a3a0f0cb4b18ea2dea05cc1030581019605c868f049228441288065047a39cc1c886eb0d0e0c4c2a7849703c10c4e3438ef9199907864529473107e078211ec0650a8e08f412488ff1eca094437b870f115a1fe4375952f02565194189406581721a3c508839108363b1c7c5824909c601941288713116620c422386bd192e24243408caa8d7b111c1288713116620c405c868f14220e4420d8ec71f160924271823d00ca1f2c35e89098892207c133826120e11f2e3e586811a211f2e1288713115a1fe48a088b310621a3c271844904ce097485a90c9178642a2223c2510e2622b441e80b90d1e28441c884468d7b125c24f423d80ca284405c8391049208f46178c35185a45842a788ad107a1a3c12884478d0e1af211ec249142202e41c882510dee1c3c456883d047a2fe434782510d0e1fba11ec0b90d1e28441c8841b1d8e3e2c12484e30f96094437b870f116a21bc459883100ca23fc4c08c4d100e111c2e38449036a12e403682d3103e08f4133907091ff02e437b8a110d0e1a3c128870f115a20f41c887ef998a07723e5c2510dee1c3c12480b914220e4462f88ad107a1a3c12889090d7b207c0f0c2ed03bb0b0404b849280cb02e403286bd0516092450883bb04a21fbc2a787130f9622cc45a8b73129a2c0c4a4876b10de1a1c2e385c10a261b040ee81e1097a50023f7c497170e1a1c47f47cb84a21bdc38788b30ed61f2c1768b970d811f2e12886f70e1e22d443788b30ed622b43fc80650492138c05c86bd0d1e28441c882c1012e01145cb87cb160a255436086b92a5e04c424f85c701ea3c341658da903ba2ec23e5c2510dee1c3c456883d09251af6124825116ee2e5437b870f115a32fc5d94065849202e41458a11077609446548b69128a251c5b08b0116be2d8c38986f7116a21bc2e381dd03c21c4c45a886f0d0e207c3f780648acf159c3fe40b9849226b435e82ed04a21bac05c854f092e1f2c5db8c968f97153c24b8beb05c102e612484e30f9626b435e80b905da094448d8b6d17b2329c591822f01363bb25b6c5470dee1c3c45687f90aea2db45e5491b9212246c61a49ad84a2092460084e318fa26b25e9c6f721ae15d25e1c5171ef11af63e5824904a232b460086bd135a2f0c5e5cbcb0a9e125c1708bd297972f6437b909d05c204ac398946518212f0e12484e305f208bc84449ad89c6374478346bd89c6094437589ad0d7a0be45e1854f179532b612484e304a2300463ec5470e163c1c1b78dca96e308bc36f49ad84a23efc7b749098d0e317a47fcf0705c22ddc2a78b708f9709441248b4f0e160dbc3e58ea7092e0b845b847cb969e138c6e58f06880b) (q (ReplayFast.packedGroup 6 0x300401285470e160dcc4ce8397076a0df445092ad06ae113c39b85ed0bc616d4473444f8a8e0944307844f0a7a167cb228da314d1116e22f845b093912466218db488e71a3c18e8413122a271c6218472804b005c189864300460fe4128870b1d2200942ac838f0922253c24ec373223d12461c78413080e1a3c2ac8709063a0dcc893860308b6270437485e5188614c430f43fb8de60b321fcc3f900461c2400b868f062616541c78023063a0fec9e68d1d015a0afc16081ab05064aca1fcc3131412005c1288c01004a0f3e59b8b9116a2223c5a94313879e0fe418980230822151c48c834087f30f3c00b825106260fe438587570e2622b45e2871311661dac33f8c011ada0e348a484911a0a356a248c6811a9a21ac6a343f9879e005c1288713116a21bc34384911e320fe476e44918e5a3b721e7c31308220c4c1e7802287f31cbc2e38d988627008c1288c0f06250dd64518a4486270c4c24e86c90da61cbc54792a712850c4e18985471a660f0c16686f30dea2d0c64587cb1ae90c4e63f8f070da61cbc77a8a131bf62d1a16cced10a9a1a9a0fdc1fb1d6d01961ba8f091c81005e01183ab05b201941c980170046369ca46828502810b6601183ab0626019400b8023004e156416c431380ca0024013430b8dc6204211cc70f25363b62032c0170822005c1858547047201941858e0b04a20fe2185c0650776094438988b3116a1dac437830b10160b4c189912f148e237c77d434b8d322d1a032c02307560d2c0328017088f151c11c434b84a20d2c34783911e820f0c1fccc0f1dc10d2e011801700ca151c16c875507f21a3c1c8834b05810fe60118c0104a252341398ef91e8d019601183ab0046005c03283910d1e3d044dd831d291a53b43848f5080cb005c2ac8065002e008c16cc38b1b4e52348998c1f05b200bc3aa92fd25c2451461f406580460fe4032430b9e0e31fc5164065802e008c128806484731ebc7a2841327d646b2032ce91004b0f0c7724017802e151c3858239004a0c2c22380651861111e00b854704720094013830b89a23ad422b40258472005c2a380230e16009434783910616502415f8093088e30c42488340888f00943478e57002e08e4176825102972cdc5a8868107310096011814b00490d0627b840b173e092620d840b1b2908e61a082490b32005c2a3802304722464a2a841b081604ec6ca42498682008c385849f0d1e0e4415c84470491127e1a0802302971c2418e838b09da38e40a54341802e09443858341004a1a3c1c882c1002e09443858c31166e2d443aa86810c7a32121fcc7550d1e0e4416083ab069718f41f443419862151c0048457072e167cb228b50804b005c5f982511df22d4200bc0170682019400b8027002e0d042cc906f002e07dc3aa83410b323dac012431390160c4c16943418e16005c011802507f204541768251063a0d2c8e984ef0e2622b4422850b1016207a08ac68f1bb9005e0128023068204541859409002e12463478391057e111e04985f90836141200bc1150d1e0d042fc80250616502414580230e0e0cbc128870b1a560c7489980170ac6111c9e58491190e4002223c4470b39005e17683911e820f0c783870b10160b4c1f88016822b008c08a8341804a008c3858341093e1a3c1c8830b0cde502420d8e5b057e1b740498165138d127e1a08023093e13b618e838b0756267436e9586893f0d04012802307ae1c240a54341804a008c128870b07f21a3c1c883410cde268472d86e50dba0eac7a88f410ac6138c8a543f9804a008ca468d0d183d0096011802509da0e4c24f868f058202b403283f8893f127c276c023004a17e4276868f07220ae4160953100a20fe4282c40b050a35421fcc41d07f24242276c023004a04562fc811489b317a428f85ec863f0c7c26c44ad99b600d437384370a89045618e8c871abd0096012811500ca045424fc0230472009a08ac0230e160454124c68f07220b0412486dd0cde396a08ac70b0046045401180250e120e2c0a5c31d0756369ca4691331096319c0b8858b063a28bc384814b138e0d9c70885270ecd052e27b9455215a052a1e7d295220613dc2a9814b82963672012c02504a21c2c1a5c56309c619bc8a543418cde014466c411587160eac4ce81150dba0f3a124d48d050a1a3c0b2838b1b4e0eac18e8db51ea20144795423987560022100c1590b1225c2012c02323c20804012800906820d2c5f88c59279908063aa802304921a3c1c882391e820c741c5884b040112462718c231ff912361fc8a24849309441244447863a15dc8994365863a321a11cc391058218f41f54201863a0eac899900106c9019634783930b320192011c02304a2078472741418826101c3a54065a2f60804205841b014e0a1415c83c91371008e01180650dee0944375870f028222b2053c92b0b32252c053803482832e5c44087310e5e2eaa032c44700ca284411c868f0b1e1e941ca816d028233a4256841d07f226c2223c065004e08e60328595093e08e2201c41b1bd108e6128823900461bdc38788af0dd62d3c77c8b44847301942ca8a1102da12b424640238046100c248823908223d9437b83c31ea908e620180650046111c18d86f704a21c2c38688ab1006009c4bd82010822102c20d892b047213b43018f2289db080449585991cb6) (ReplayFast.packedGroup 6 0x3c4c35840cd802610540a18e5b0bde1a3cb178cff199603341c887431b6a12ac15f827303de20345329267039107be75886611eda381c12e8f7a819b004c20a81431cb61b94347962f19fe332c1c69431103e237c06684a1117207bc4a18f5b233624c43ee869502dd07be0a181ff04962dac7ad41c98d022ee20b5c5f11de1036e427824b0cae4aa2066c74309560b02009c01329160e546348119019a1f642a140cd8026522c1ca8c690232024420c840900d30a1401a4013872a1a3c0098069006600c400f91991b1101a600983950d1e4664058868f2a6e004c20c859b1316033426384cb01ca103c0fa807f03de0e541ea80690c16181c4a195651d0a256435183b901b6177c1b989cd06721a9c892406987aa01a2066c3950d1e4094ae485d50199004e1ea934907aa568c009840902d5004e0098109166105ae2cd8ddb03920f54ad1816b090d07261ea8a0f00d105ae1ea80b10b360e540b58507178e06a40e4811b0e020ddc37486070e210f561ea860b093d1f6620a94ae893f166c3888415093e1a3c9e543d59666166c1ca868f199610243ec801b082a1d0c3a583d5093d2cce04a80cb01b2548c598c013081e13aa194c6ed0651159e34482f90aea08bc2b34b2d8e5a4d52245c0f127050bbe86490fb04c23a5213ac785091612d404680ed1ab24c6c0f3822d04ea0bbc8bc4b25898634da591c01d27792c7e5d290c882c715a40b140b78812005a016c02d016e336a58ec6ff21b1123e344848e96331cd497182cc962f0c6465c4b158dfe4ad2589c1ff1ead2c1627b85570e0227bc581c40b1d520db2137c65505f2090413785749603196ca499178945f197c8f74a2584a23be250ccb79002d0e6634082510731006600c8ee8941f08d4119803493d30dac381837293831cb449d8db284c727044f48e8f04c6394a4f4c26d04c2431a4e0d0f91cce099485349b980c20234259927a935b1cdc7c949a18356069c08c8046933f150429e84ff2399264e3338e5a9317023c04a84ae87f709441fd49818cc21b024b8c4f70816106c5c5494f8eaa237a35cc6810d7125263778eee883f151c4a4894f1c5616cc24e929b1156459445988750e1213fc18e8c8723a617bc20f8124929f151c4a48d2d129e08a437b9141100222dc4aac2510e1d253ea51894d881e005a4a5ca5d0a9629824a4c5b10b12334a29cc5310a72086a29ac5350a5e086a15ac04f1c4e44e415a9196858b03bc162494797da52ba332c4430cc9251617c830114d9250e07292f092373aac51d491986ee0384959490984c639b205cd2470172020a47fd5a31ff10a2614481732759237e3469172918f1c0c75e48c380b6018473a48c1808a011c9428bdc91531cec39c80050352070c79d48a18e7253c225cd0b1097242e244ec5b31181223e49d86990495210e52882fd14ad0c2e36e830a863f0a1418f48298826101c3e5891488d30e54234417782ee403c0bb8edb1e91207ea768c790701204634385ec8fdf1b8c2fd83368fb3332c01a8235123d0cde3848933066e00d23e5c159064222a412944fb883613ea190c7090641161e38185868f4b194c41447a39b862f3a3c3c05700691b5634486550d321b52386c6890dab53dc24746cd8b42575a35ec699263917b632985048bd3183c02b8b828bcb1bb43778ece8b87102420c89328b3b33842a045878ea2262a055c0ab021915de4c98aee86bb1c0c6b5835c86430c84675455982b60724670945e818f0c741d5838b018d151639b873f07d5147e2cc8ce8882f105c4cf45058e5a161a277c7090846093c25644ed850a454224fc0b1072a166ca458473034d12767ae8ae0877b56841de447382322fc222fc3d503250b861708cba88b72c5c1f88c0a889f154c2d881dc888f1cb444f43cf9a822a1a1dbc0311bbd0c7e300831e876b1a1c94043258cd238a20ddc1bb118d0c4e3aa8df681b7024c06d42a381fa28620eec58b0fb251920a5c54d07e100963aa806f07560a8ca4640238726572200bc023002e00940ee814b0836102c6d689331c7109fe1ca8e8c829700940ee868f1376008c3838251063a0e348e993cd00a20b0417684ef02961c4c45688450a16202c5098f0683bb00940ee85f9145e008a0eec02503ba19a400b870b04a20c3c1b9909521da111c38583730cd21c4c89388ad08c2211473e82670d99077600b825118020f3c6008713115a22cc422876b03ba33ca094c6871809009613f8411076a008c51083130252151c00b8025072a09fc239802f0d4a05041db870902b2140c1924129876a0c4c1ca80170e16008c510831d04fe0944239802f02d205048e7839704e6116c72d85ef1e9a04ac09443f98816106ca8989330d4a271c6ae433782b20cda13fc0250626005c385875704fe25ec1dac313004a009a13fc70b004a005c12883130eae009c1ca8e8d076a1c4c456884504fd0ed63858bfb1eca3be213fc3c31e0e35b437a880b244a47cc3438d46804b008c1898025002e4a54881840b0276190c6ca402586260ed4012854707f2005c0118595072a54f4347859528620e542098473005e05a42818c2119de050413f84311a9e17545e643b587f2104c00b83130c860e3c011831d0e120ed437189c702d222721dac313071e16540118c2117e2361c0b383f9080e104c38480170c86270474883c3063a))) (q (ReplayFast.packedGroup 6 0x428c3e787750f02075c779817d013a18a414590a505ba4f620ebc7732522075406484c311ee428c0cb808f18922384592828b2abe0b0c13e41b1a16a42e40d880c909864e020d8c5252162065c85980391ee210f42938d9703623f5a0ddce51087a01120d8d1c30b91067e01c8f71007612fc26090b3296e42c208ec0391ee214ac08e41979bc642d209cc08700723dc40648111037e492428d82c30f422ffc3c0879b207100567eb81b100723dc4088805d02fa03b401f808d019236e46dd85c903b61e84934862f0b7a1e043cc87c50f3604e409b84890a12012c22e841d18820fb485c82750029061e2e48fd682f305d40be87631de503d607a9312823b37047eb410f8ad2567a03ac4c108aa1892026c353216d00e685a80752162013485b918d1ca2110485a918d1ca200e43b18ef300aa1e343b987790f3e21440878509028e045c08c85071fad043e02690b702f216f42a8407580ea00e485a89c9082a112c26080c909cd01d601c80751de61d8c85a4075822e3f5c08c901507ea043c21e845100ea3942087c1171fae046480a81b7023a046c087804d216e05e42de928d24d218bc3e287790c5640e49428e510f1a111485a90bb09821892026c179060e00e601c8ef3032e40e40c69015035e067c026817502f2032485a84a5048a061c0c7d18d1ca1061e85885bd01e207a43e287c70eee061c836907b03ae110485290b71c36175a0c3cc49094a0ab415282b5214a428c25c87cc807342d40dd9015031e061c81c820f1ca203ac0bc81750b7a032401c90b708b2172c2eb90b9094606d412281e92162182430687c509ce42ec128825f10e2131472386648073024407581750b7a032401c8245216211043c687750ef21e043e381e91b2606cc85c90af0986188c46890a30c524292122c44b298d00e601c80eb0912128c04f91970f0a42e43e38d928377061c81c820f1ca200e4075809702f216540ba85bd0192057c31581a70f8a1f0c39d87770f021e3404f843d091242d41a485e6830f083c7288179030e405465890b501d6016c2de85d30bba462c85c90b721660d4c0dd856921620b0c48984c111cd083e8c690b483330b0c0734179a16a05e421e845908ba112c72890b1041e3f5c0cc90b30666365c77988270ec618bc0c685068333394485890b703320912107c20f00aa045c0a2401190421e7c2128011251908fe11f8a3e82f305e429a4199894a12547798353216505e60cc90b1041e047408b811923c23f5c80a8489036e0c849b487a124d218bc3c087c508e642dc29e85410b3e1c046018bfb189e150c7289285207242d42528ef30f9205e407688f903cd150e3bc84410f1a42d42528ef288e7083c0cc90b10ac603243808d2717da394430186072176097c2218a588333083c23990150a862724087811b022e3f5c0cc85f90b5906660db83f528f631dc85990b926d215a40cc4543841e01541fa841d0a73004c0134535841e2fc2239c473041f083c85a44cb9b2e42c2122c0c90489083e26580c9041e091625f84e8841f14d422e8e51087a132c064862d2162146485b85092166083c85c84c309d1083e1f7824506a640e41078ef28a6b138c265c0c9099642c426095328997146485b84a5092a3bcc859918d0995141e9b49014899739441a9c44106670fbc25996050f190c1e2a9814285cb045c17a42c58a5642c211dc5371fad032606490b483b705f492785c88193042c07f8105214a3bcc72880c903ae229c29a906c8193032485e81051ca2042481c80ff1de6042c85280cb0ee61dd43bb8781060e10f41a984bb216e08ec7b88333058a14648c883f5074e015431d863519a214840ed42c59ca2016c04390b10972110c5ce82c5217642bc851860b20da0b9499543339ca212ec85b85cb099642c422190bb05561224199860b20d9132e25d8525216d12ee222844121760e9c8584353836a06c428390b91fae42dc220853721610c1e6f190b323d242c422590b323d242c406490bd020a394408590a514b20e9c3cb42e582f20df480a423b8eea1e040be823b1ab218a4836828b05ca428a165c37d2145076e5f680528193042c85282cb020a394402d80ff1de600e40438109207203a406490b10976132c85b84410f9e1dcc3ba877b173a20d43c087f5215e06d40d781b1217240547eb835320da4cac14981db17ee0c1a1a9c11f01964ee438483530a722d5a29ac60b0f2d132e08490390996141e0da81b12172149c7eb44cb819242c425d810b214a0b2c0828e5101fe3bcc01c808701d22ec40828e51021642943cb860b17ed032608590a50596041472880ff1de600e40438109207203a406980cb08960fd48e380c90a4a14ac29090b91fae12f40da8bb10b9a2fdc087821b0f0d032622580d307ea471c08590a50596041472880ff1de600e404381092072032429b8fd7099612dc8598495231616c427144cb83620fd407480cb176217345fb810f0a6a1e1a064c1051ca2042481c90b702164294165805b01fe3bcc04380e9019e42e42df84bd036a4e0c064817502f215947879014898f2644613449f95b2078c5214487999619b468643b98e0617e42e18dea86ef17e464343398e822aea066c68f19fe332c009962f082a033412592a90e5e0e343a18db509560afc1398205111e1a04050816f10f6203445241ef82de) (q (ReplayFast.packedGroup 6 0x47409c87a1202a1eb4087403f80723dc408890bb0042083c728878d0ee61e7c9469369230a06fc80a90af21722344039803e809b1294a6340438022464426090bb004200e47b8820f1ca200ec00a9039032e42cc04680c9038a14dc07a878f21720b0c25a8043215e07040268123214a256c0798bb0809b17e455e40438022130485d8021041e005481c819701924d2c48788f32abe00fe4ad8b8e802342d48c690b5007e05d400a90390022071485880391ee20324728803b008610f42208443216e42ec2ee928908fe57741dd90bd009a0184779807d09121284251809f0a4e06a4762877f2172387c8578809065e189a03ec015207242d472880432162110485b84432176177415540618bba1294155404d81d63bcc25284e2808700e47b8803b216a00fc0ba8197216642c41f78061002a40e404683331b2e0304779882b0f3206243be901500ee319408980f30eba04dc852822b1a8a41b40278e1a807f42d40088015207200fc2ee85d30bb242e40218197216600e47b88e1f28aa4f8480a856906e9010e00a9039007e174c01c85dd118e17647b8900528aa301c384893b109e0e5c44e916b111d00fe00a90390022071406481fc8023013400880391ee23f5c0888197216642c41f784b300c2005481c808d00fa365c04e87a1106e1e0422984750aca010c85c8569202a02f40ba81891de600fc04f80ef01461d74852828b040e09dc60f90a2817b005481c81c3087a39340b94043a162065c85983ef09663f5c008807d085a010c3088204808742c40cb90b307de12cc7eb801100fa10b404e87a1106e11d42f884530f4e203c6cb843d009a00e47b8811100c202340648db91b7642f4aaf86a10c3619c434f931f20da010c3ae820d017a15ac80a40bd80c2065c859808d00723dc408883ef00861d7400a903906fa42bc0de80bd017e387485a40bf80723dc402187990f02005481c8175031204dc779822d014502f61dd83a4813b065c85990b11fae004403e8d97087a0fbc259804d00723dc40888061011a03241589369230a42e480a90af263e41b4021807308ea20e43af820b059501ce064809111c2065c039407d80723dc4088819721660fbc25980c91046209c41b862f08ea0ac49b4918521724054857809111c201ce1be955e809b3f5c8588197216600e47b88e51007601cc0268d9680e700e47b88e51007600447eb8111032e42cc85883ef0966018400a9039011a10f485a8441088642dc85d847f217a01c485c81bf05624e3c3d087a9040e20dc4158475085a557c350924901e603ac8528ef30542307a038c015234e40e2026c827105618bc3be80bd0a35004685a84892162005481c80c900223bcc0268e512356117429e85d3188101360cb90b3009a0054039903880233f5c85a8489032e42cc85884b3002a40e401c8f710ec6062480a81b700e242948c68e51007603cc00890b700e711649e84011888201cc008877280e31d8c0288e1b1a89005600a90b4809712a40629470802b02740da80391ee203b403e8fd70b9249a431787c50ef2005416180bf03ce0eec8c68e51009601c200ac09d00fa3f5c01c8f710222005421e8197216612d40da808d2492173407890a50eca394203ec015087a03b40cb90b3013a12d40da808d231a394402d80f100fa405404881cb01ea42ec0c790b70a56061c858856507de40040bc848b137216f493c842d0c2219bc38e81998b56138a0c7c0f100b6065c859809d096a06d404680c90b7e067c0cc848a830f14ac858918d00fa40540c38197216600548c68e5101e2016c21e80ed013a12d40da808d09161e2c2de883708a612242714187839605e604880c90586039c26290bd05ae0b4416590ae81eb111422182c5216d01f672880f100723dc402d80ed032e42cc04e84b5036a02342b48c390ed21ec43d5931b0f820b0c0f383bb00970bc49e090a4802b05e480a8091002a072c0c781972166027401c8f710192016c01d80f100e61dcc41081d10586039c26084ca802b00e47b88fd7002a394401d80f100e6257c3b9401581ea42dc22c81972166032402580151de6129403e84e282f302740cb90b300723dc42b487d5031d03d6076809d036a00e47b885bf031e00ec3e7928f1d9503b601c81791ee102760cb90b300723dc485c81b1013a12cc25b90b1216a42f4076820f1ca200ec3e787730f3e14dc0c340ed81ea42da04ed0b501da42f40d890b7013a03d625d818e813b03b485e809d215e06cc0cb90b3011a00e47b8820f1ca200ec07887cf03ae1dd43bc82c9059e1e043e390a501ea3bcc1508c49216903d60d980391ee205f485a8d5901ea079c14590a507761e4a076c09d215e06cc0cb90b3011a00e47b882d703763bcc01f80ed216a07540c781d780b6075a0eac0391ee206ec77980ed013a42bc16b81b3036242dc85c8197216602340ea8e5100b6110493d90b11c6608ea0eac43d19fd06ee0d890b703aa06ec0648441216a42c4252824483ab027485782d70366065c859808d00723dc40ea8e5100b600ec07881d7a45e1f3a0ead0b9019242d42618c490ec6129422e8395018a465c272409da16a063c85c81d5019242d426188f7214606c485b81972166023401c8f7101e2027422084bb216242f429b82d118c23f5a04ec0f100723dc401d90b903aa032485a84c311ee) (ReplayFast.packedGroup 6 0x39d47308e7f08620a3c8cd8e64811f02fc0248011002a17442d98af70c2e0cbc21e808f040a4382060c70904323aec10d40bf809e0124008832f007e10f473e809301463c4404790de809f00fc0248007009a0c84384804f138e233491182371266086c1b1852d0a66312423540a380921744003804d042e20a2049c049000e00fc4ad829f009a012419088cd009200fc4ad948d061d023e9bb8788809b024c0108095009a1d64491404d81b2035c02485d10d5d0126003803f087a08540248611086a2d9419788c3009a0244049808f012a00847888e7d21be447488a902301d63f84259882724f218bc92b8fed06ae442c0dc8ede809b01242fc8007042a2d9461089148093001c46294e501ae08544144007802a103c00b804d177a001c57b872f00922d6c5cc841117461bb405180bf2ae22c4205fc4ff0b1e05b40f240a397322ef47518e43013f222c420915a800f00542078017009a2ef45cc8007007e1c143d784130bf217441748407013e13fc5d68bbf064a275c6d08bb4809b00542078017000e013438287af082617e42e882e9080e027c27f80a2817b3d9c7bf82671bf1028e026840f002a005c0038705082617e42e887af05d2101c04f85030dce01241e38435007e0c9427092d30d52368429184ef029e1b9c1f0802722c5027e4e687e2809b103c00b803f002a013427f83d1040a05bc030896105b61c2431c40598d620b8c030404d881e005c00a83d1007e01341028060809b103c00b8015207e2bdc0248007007e4b8497e919b02de258497f856f05b6016438481070e6e1cf431c841109b2179432a804c80c3018404f8e9d04ce428204fc26d04d2392a030d1051ce209ac8474049802a103c00b8007007e332c1c68e5b0d1e104c20889150bde17e457b8db500c2025c04f8ec70d4a01246898bbd17323a8c34a94750ced027e04b8d1304e60a843588bbd173202844458841092501863478ccb071a396c2fc8db5002e17bc68982bf04e601245d186ed177a3bac57b404987a23aba01fc0150092103c00b803f000f024c04780070d1e22ea003c021011e024ca7c800712ed00fe01f8413235e11842288049002a4694081836f06e61c2403980610e6e1cf439f8f2907d248e44cf409d8e7e1cdc2a293e907cd00fe01f92470092103c00b801508ba104c8d281030202026404e85450c6e43a204ec60f2c5e26443f7825481330e341ed403f8092103c00b80150ba2469457b80d101a61aac228803e80fb30248a7404d98023d0a024c04d009246b406588cd020a034c067931923b2118c2e8801508a2104448a8461042e2fc404c95a1193e027457b825100fa028c125809f1f41028e1898026813f05cc1258fb31efa3e247b08f7b1e9e06bc325409da35a56847e2803e8133005402491ad019601341b9841117e2245410b820708a2034c98c91d9248e118c2e895a1193e00fc57b80990b66414c7c78f110eb2437c76190ec809b118c2e88049002a11442308073009a02748d683712b4200fa04ec04908a21184039809994222bda026c04908a21184039860d0822117423185d1002a46b48ec93192b42013457b836f1142091c0928bde80fb107c5ef404d8c0e0132039c029005e2f8a026c049235a56842318c2106de00fe01f820e808f432c8a9861d2279010e8668619227d00fe7448e98802b157499d91cb0e021d4c00a803f1e0a05641b5403f802a4cec39b87010aba472c694803f1322010c231804d122a14f41a694fc80873e4c3078413044100fe00a8d290e02157401f8043133e4692021c55d1a52472c208933b0e6e00fc023873b0ea63e7c923800500c201248d680cb01a2033c4e3815d00860d1495f8c8720d101863078413234a032c4e3403f802a4cec39b870108221d4c2ae8d2908d6103c02690050c1e1d3ca5780150aba34a4380933b0e6e00fc026c413081e11ac26184e90196267c48a89c70a62086c307403f802a4cec39d87370ea63f7402184ff26761d4c00a855d08d6103c2099471000a174469487e10822179401f8a1e802b157499d87390e0200540268bf5286a018470f40719cb2242474d4061802a4cec39c804d0e0215745fa9435023e48848e58345190e17f448a404da676005439d8701009a369c030853302b2281c48a4061a6761cec6d3831d0aba1cdc8da8061003a17a2030d33b0e761cdc3a987011a52157429f885f236a140c307804323ba4afc013905e809b4cec3a9855d06d6472a021ce6f119900ee649834f19f1005600a852f085e1c042ae91cb26761cec39b8753007500fe45f824b255224ec32a86810a0900ee20986070dd202641b58e6f12650056297842f08624cec39d87390e6e34a400a87df081e104c372803b192216ea01dccfd03ca05c401a403994a2196c52b40158bfa1f7a008c0150022112c85a4015a16a004406484c109ce0324008804d1de613040cb90b3007e0e9c85e84b7002a40e401c8f7109121284251803b1fae14dc29990b90afe13ac2de9199008640540c590008087044c0bd816280770324008804d1de613040cb90b3007e0e9c85e84b7007601c485c403b841e394407580391ee200ec0df81390a3640543d0817b232900fe1078e510022005481c8197216600e47b880c9217642d426080431fae013477980eb007e111485b8525075242e424484b5037e))))) (q (q (q (ReplayFast.packedGroup 6 0x58c377822f26a645e444f839704e60c7410891f507022afc196838f1ea60ce20f7c05914de09f424b80c7154e058c377846e80b309f402c80c703dd08fe34b8ac683df2a5c0b186ef0d02062413e8901092e054c5608863069d054e333802c80b301643278189154e0c04340827d092e199c56086950d76224c99f816280b3062455383010d0209f411f8ac10caa17c434a86bb112622543fc888510f219e41a78273152e1c0c0b18153072e33fc02c8229162e0c9a02cc68f1cb607bc371856f00b108fe480802c842306245538a6f0b7a009c11f8c7504210a1e342818904fa125cb01816300f22a5a13ecac5092e2b1c34083fa84ef0c041cc427597ee062212fc60317d9091626881f71892404a0dac72d1102233c40a889f100a0e6c59683c1060a06d211dc9870e7248720cfc5951bcd062601c88eb033e13dc881840b0476299c38081891a5108ee01c840b14d2105452d841114b24a5447580170cba181c94d88b3001a1dac38287a514c5067e0cf8a6704a2097c7ce419f94ba1bb412f80391a52199c531864f048900e611d819f0072199c3278a5d0dda097c53182458a0a29a201cc2450a7229a401c825f8d02299201cc72d146a00e42a3819f14ba1bb4530825f1dce295a12fc19f14ba097c11d424594c200e42a3819f14ba1bb411d8a5b0d0e091451a8a650e5e3b9c52b825fac0629545c48162848b09143478026848b296c0cf8a5d0476005452c8a610dda515c534872d02c2297c2c782450b3e07442bf424594c2067c52e8a5b0e5a00e42a386ed076900e65348a610476005452c819f14ba152438086ed0e5a09142fc86670e4a1cdc3a9812519fe295c12f8a3504ea00e40098be68073295c3968a51007220cc28642758d0e1a2452d801314a1097e0ba81e31dce16bc0ff86b720cd091652c870114c6575c2cf85a114be13fc29d947b0afe16344088a5a833f08ec475841114b2097c53487010aae13dc20a8a5b09c61a1c6e7819f0489097e12f8a6884d710441058b0484bf08ec2088a59082a296c2a3868709ee1c044758163033e1bbc122c5ed14c508ee11d82451d4e104452c424594ce08ec0b181790452091452d86870dbd091620a823b94ce252c11d8a5b002e08a43438a670dbe058a11dca6914ce252c11d840f14b108ee32e80f114c908de4bd8bf0845b2d64a97404f8df6013a039c01b00e5088614a84c6838f071c2ac42198c023482107c5f91325083638284ac841710441a0420789fe12020fec3d71e7d07a628083fe83cf1a2c2b041e58686212a0eec689285500960fb83ab291a00940048c1f050e4f647e4402d8bf21a3c6658125175e336c18e802c83b71a2443041d7930e1ce447841d58dd62c620e8c46d1b19072e1c78380838b1bbc214822f1fa5070e2d9929a836b0c6c81d8e350eb6478c25e81b513c507063409528837b0c044d38a8e8377098400841b985f20bf45c241b78bba23fa0d9c945108506c632a90ec835f3e343918fa2835b0c044c04179882a005a0b9cafd0d2a2be20b1c16303162a440b98178831706b4545818b02c506b638081630aae13dc54988f502e62a1434384111506067c54686f90d7a167c2d094170a7e2a24a3d81ad03b9067e3338b1d0bf21c943a9841b0816063e4e6836a82e710540b1c17302c60f3c5138a91033e06ca0b1c01514a6058c542868715261cb479a8a9082e7058c54281b1150606bc34390f31526294c0db818f02e617b4546418f95262a2c0b18a850d0e43cc3968a81066a0c0451c818f1d3d05ce0d78163036205cc52990f315261cb421380c90d1e2a3c53586970e1906de0d78173036706cc49a8a8c8367058c542868721e6141454941b1802a05ca0d7c173033f06bc3308a5282e72a445838a9315221bcc0b18a850d0e1cb49c3416382e600540b1417382c6067c8798a9302e6289a0d7ca83002b19b400a419f8d1a058c0cf859b00260e3c8208026833f2a4c54786810d1a058c879872d1472067c5458ee715021d4cac6858d15121684940419f952605ce54786970d1a1cb42c98d290c9e294c386819f2081058e2448a8715261cb454886f302c62a0c0b99003115a2544547419f871a29aa0cbc373006d063e2cf85a11c422a220c5c8f50e0213dc6949103081606263018b8a830f164c215417b871a37520bcca850d0e10445418a930cba3be20b9c415079d058e2078a84829f04cc19441399e362bea09bc591285d049602b860e82470c747a8411fa1de425c1338e7e823b1a2c44f4113875e572a087c709191d02be1ac863880d30e341608b0d015e01a2025c0ff0095040e1c58283075a0e1207ac31d226652340b88285083232ca079c68d0026009c6ee8a11063a11e44c140f18d0237fa077c241002103b637a8e8b0c41023e2d9808e81d7164c82040d79cfe098487740cb9ad239fa05cc19b017103267c9856d00ae4e12062c44d0ad903063408896817f17e42f440a38466024e11a8cb2811f227494d88b7103a0efa03cc6ef00f101de34a83011105013e17b804d87362752024d191211100fe3408689183900de02485d1000e00fc00a843d065e0c84008804d009e02fc2d98ced15ee18640518093011e3bf46f28f0b2462030492980350ee600dc03b408f80920c84003804d007e174405f8ced141e16cc00a8b5b00222bdc30c8617011e) (ReplayFast.packedGroup 6 0x234045886528a628c2111c223046228c41118917046227fc044808d288e1684511808d1d2508c602489110462155c48542318092151c044808d1f81088e07c8753044625ac01188e284470e2c3a9896b2292058c48580490a8e0224043813328521ee44238510831b0234043808b287a513ca2940f9931e1bbc518872d011a022c7988a22815b0ec41d94035806a1c142cc838d015a4bdc2fc8970806b014c0ac836f031a00d42cc838d015a104427b89ef0a3e03e40d2805302b21a3c3378ccb279609544ad8188831b09bc056c4f70a3204ec1c680350a3e16640ac80ad191226c4205892504624dac1d7952319be3282056c38d0c8608c41fa8ab90dc235ec62b8a1480a716644c3815909ee1c042ab836d07ea04ec024813f0ea21ecc029820f04d500d62cc815909ee024470f80ad027a04ec0c682970aae1c042a083f5027e00d4029873704450a5e14b8091015a04f409d842302b2160c048813d0e0a24ac28c8650852f02b428c809108223914201416182b20dba056c40b015903e68d5807f01f206aa056c16904de4a540488599071a0a5c05680350d1e283c142816107920ae214bc26f0b320e340d5829707c651e214bc16901220e343478a0f058109be2cc8987252a38b209fc38d28f100a60158029027d092619682d2846300d449591708447088c45d415984de1a3c1c68e5f046205641244231871a1a3c18e9587082209bc11885fd09ee416c3848d030a2e51e46da916706cd09be18e86072b0d08c618e95870bf617f427b905b071a08c420d833684631a3c3038e5e827f00d49bd813e83d3170c6e3416faa22001a0b5c52d28b9058627680268293344c009917c8243050c010951b1f1d045e382865081d701241b740d98af642b4828851c80c305bc4b0806081733e2c4b082b8816b050c92391e51341029606892c28093062405c804880971a5c49d404985f6012c3a987010e4a0294305804902420e3405a80fd0566312c0a440b5822e012409087530e021c94af4838d242202d41f492390a060ab205ac38d01f6068c8d8801b01b202d415480ea822f04841c687530e02012490881170496058c8f8824106361bf40b0887d0ede0ceca3c839707d212ac31e41618e02045c125921102c647c41a792a88243012409592110242092c50d816304de47c2090d6270175012638092110092058409081170496286c0b181e904e657a41e58c0d0632217c822859f0fee45947f2893a82430584af4804907960f5c38092111c3e0e141c186e702422ae416b94c882c357a402483cb07ae1c04908868f1176058470f828507061b9c0908ab90462316a0b0c701022e43cc125868f117609cc0b592a8809302643809211009209cc0b0811703d3286c0b1822f052e1ff42ba91f082c31d4caf4921102c2068c91c95ca82c348441c58e1f005e04849d64049abd248440248e1f07160e1c27e838480931c0408b8a1b02c608bc0b086e70a820be402441618e0257a43a9838b2b36044c1c381e911ba1ba40aec4ff22c5045e27b8541141a14fa052d5e9242202948ae88d90c0a303206cc0b3016a0e3499e40a58096045c05280d905ba4844af4870102c233fc16183d707960bc455c86e702ba14f42bd838282bb0b0caf483d70ea648440ae80e101fa0c44625947885e303f43a9801b23ee02cc34893d485bb4844af4870102c233fc16e80d907960f741eb83070d1e0c2415f831315720bc427f891b12de40047114313805e3c140908e1f23390c1e90895e90e02058467f82dd01b20f743a9872525c20bc430182e285e32ae427f916312de246a171c50317ad0b76908870102c233fc16180d98ea61c043058724814b029402580d885af033c069933302b908c600d801f188e057206cc7530e021c94af49211277e0fd406c80e3099a08c416b815d0a7e217c5fa91630c160b0c1eb83cb07050b5e281853f055b04841d042319646015411841178e02012c156919107ea3dd408b8ff4855b33fc380921102c237d47bb8f7302e711040274161855a050a052c0830102034c4e5404b8172029417d92110ea62c140258aed02162b0456d8af902c22b92085c27f004d012e57c82fb0ea60b6c0b1845709a216d42cf84e71ada042c3e9804b072e04ac3a640b98ea610e2052c2fb0c2248443808b0501720b5c16d80a5208e0db40b98c77248a14fa16dc3930ea6256216bc2fb01721d4c380839312b21b9c37185150ea60e4c4ac80a5804e115c025c5b5072616542689041199e139c052804a82e71d4c07192e1087637f205cc6110ea61c04392827f24222c14009848704aa0e4c34780b90d46013c271817304822a6c54e8a9f02c22a920b9c04f0c222c7c1d390cd0d3205ca168c72d0da9045e08b88dd17d90b3e16280ee85972eec24742c985f2318a162c60512c20f92161c9671be6099c1308f62856b0be41808be485633d7c73c42ad89ee0db2152ca3714da078c53a429f893e2aaa147cc210e1217a42468034850f1b3c13ec5b30e1d08fe180823c842322bc4aa41ef9c7a1bcc1288ff280ef1a0432a8076809f013c56140598d1201e2027c18900b229bc11f81ef152e0844553804f158d0846108864f00b20a1c537421183de2a5c11f818900b229bc24788930ff215d40b141ef847e07bc13e87030312016453782f90d02125c3279603154e)) (q (ReplayFast.packedGroup 6 0xe5c1398f37053a0c9c0be80868113022c0b14087949a0c640e5405395fe0eec02980870eae042a043ca0900a70eec043808d00a616347314053949a014c0448162811b021c1c680530e5a058c3778ad316de2bec8b2886510fe2a8c18e92db06ee2bda045c22f14cd021e53d8163149a1cb402980870113113c0a78ade810f058c1dd86ef1d6625fa042c65503bd014e3408afa807b046417a401f803e014c1dd8a11010e28ac0e188ad0fce00f4058897301e605644f2403d810a247400f808713b2014c51586f304a200f434384d506022572042c01f010e005c4ec80530776284451581c3115a0c743f388af0dd6021438385f901621a1c4b982350466178483a89f8810f007c02983bb1422094404680870112221c44588af1082070c389808b287a277a045c01f081e10544e7854d13d90226397801f00a60eec50886eb011a022c340867d0d964a8413e4053803e014c4aa801f0de624b2029c05301ea22b407c8a8f115a04fc3db8089010e1a1c09e893d2852279420a89d8827f22bc00f86eb088e24b209ec01313b103e639786812922007a07ac8ad01ea2214045808d28a61fe44bc899512d215d44d740f5803e22b43f38087011625cc344829b0452005c079841513c903ce046808910aa504c4fc87b7003e021c547942901e624f2061c8ad0dd653ca029c053115a030c456885514560e2c07c8dd712e603d450587551e82064207ac855107a0214044808d010e50f4a2389d901ea27e207cc8ad0fce021c045868905320be44ae40c3910a21543fc87b7003e0214044808d010e022c3408657018619f448e86d7132a25a48228979063a52341d5828523a613ec4f69429282625044c18a048187007c046808b1e3e070a029c08d0116014c45688851386514c4de4053803e014c0e189c280a7284400fc22311f6014c00f88ee80a723a4061805302c5030e117816280a71bbc17e80870116030c369826e803f014c00f8089011a021c09e8a05128203e44f6941310ba1efc0c640f981f2060409e8a170ea204fa09ec181122e014c07c87511bb204f44458841039250640c389d08393014c07c87511bb204f4445885b03222194044808d0ae61b1c34088bc827b03e43a88053011a022c09e94530323022404689f9282615c44f2859f02b20dea09ec85301f21d443478191071a50c446f859113b204f44f24191811a022ca29413f8b2204fa0c0c01f0302250449e801f00a6064449c4181925a014c6ec8089011a07240c087b50f7e214ca2389850dde1cd434089f88393088c47d4191811a3afa029c053132a072402980f90446270c0c88751142e06040f187bd103657fc4b4419180a60e3411189c30392077450b818103221ee44f691f5108e04cc84f41dd871a077407c41c980a6007c4a0419192d645220c6d4291329014e07c801f071a06440e48053031a282c0eec58912d641020c6c08d0116514c445884128322412029c72d03ba1a040c68053126d077649e89d903025044a0c4053811a022c0c087bb0f7e21ec02941c98322088c4de818d136506463968223011a022c0c889bd0d02514c43d947712f9064627f81c90322167c07c858d071a1a44820801f011a022c10f82af28a5064607c858d003e0e3434890410afe07740e48191043f24f450581e303021efc43985c48393022c36186cb0df21bec48e821f0d2e072210fc0f9010a0ee44d141dd8b1a007c1c680f90d22410404681dd0e8a1dc449e8a0b03c6483c0c041dd8b1a15fc490819188f602340458f9b072e10644fb413d8dda2dba00fc927044608c400f80268163021c04581dd1379014e33e86c50e6900f634c86951455007e0098053055a02c4043801f00a60e54044808d01163bfc629837d1e2a04f4ad181ab0b320a840c88911120a242c49086830079064604680870e8e3c9c2628f20827b02c4043808d18a6022c77f837d1e2a059c029813c803f014c058808d010e022c1618eff18a60df40b38f15003e04f6043808d01163bfc97685bb1e4e3c943a382d6803f02c46298191011a021c029821f01163bfc1be816905060a141bf8085003e1d2c09e896b128611a200fc087011a021400f8ed30846100448e820527e2094c77b42c380a60ab624180e309920b0a029c0b1072a163c0b681a72b46014c0098085079a05b4629896b208e363c2c7839502da069c1e68bc70b0252bc37382c111e656b2150cdd90112023450289df13da1bb4a098853117a1a0c51540b181620a8415682d78112023450289df2832014c41d941f13d90ab615080b10112023404582ad13e20b7450542ad811a0b5c4e88ebf13b10a86156858f05e20e54044808d011640a480c82a905421db4ae4901d205a1ad4810871f20550bc624c932c855b05b4044808d01160ab45058a1713e20b76a29888b10b6504c0298ad8855b02c4044808d010e0ab402982d7140a27b4a1e941d28250b5e16b818d13f10b5e044808d288e216441f941885870ff424242ad811a277c4ec8ebf02da274214bc38f17dd08c61c7823084df021c04581dd0d1245da118c96b17dd088e111823104d7156c0244231846224fc511826b13d6263c340872f0112021c0c1426b844625ac2c882468463288c11882230eaa0224046808b04fe052470689fe846325d45118963131e1a14043808b045e08c43f2829a8463) (q (ReplayFast.packedGroup 6 0x4e40c5815914e50a6e14b80530316001c4568631025238ec344868703160a6c0ac85fe85370a5c09c805285330a5c0298aeb0de61cb40c585b305a60b3214bc0c703150a463408ae68317062c1488c7b198618c414b8c170d122eb42ba91f5088e2baa14bcaeb03160a4414b8d490d0e1a3c63d8cc3063618c43968447114a47d443c876b175a0c9c1148d8b069e2bdcb17864f19010a5e0c58291167a31ec14c829715d50a6609984151ac90a5e396818b0522330c63d88db1b150a460b18aeb0de61cb40c5863105220a5c32f8b930422518a148c29905222bac99b82510de61cb4166868102710a6657586f30e5a094420a8297802e08a4166868718ba47bc652429184a22bac3968a730d12062c3188f4a831701242ab85470316291456b8a9d063637ea076c5f301d90a3e56c8a4702c50a3630882ce850f0a5c013427d8d3226a213dc24101de1c8c7bd426f8dde0b5400f42458726256211bcb3f131a3322087c397021d08c600388ad03bb1bac44087330e5e077454742238a9a309207cd39d21d1011e64e80f9051a3c0a021c043008d087e01f854b0e3507e61698681045e116a06cd38501b107c634381b483cf0b4c82e8f3283bf1c2c64640439b4a010a0c6c1bf031905c62a785491ac9029e20580a68147028c13981df02e217bc50981e703e22a3a0f3ca131016221444086790dde31b434f8c7282e30d940f340a383ce0c7451091cf02e2028c65c838d0d1e0ae415f8943054507c63778e5483cf0c7426981df071a2aac4058ed111021bbc4068c6d151e31cc180808483bf28840c181df02a631c20efc1830dde077c11a820f101635546bb41df863a07442fc8a2119b5060e0e885f9063a28840c18b828187030c003416f82de0e8a07ad1ff0db20cc2038c0f500e10746119831e8253001c45685b30dd6220477c873115d5001e003841502f208a400381590b664a6c0e88bd1025206d20e8c27d1d0e09f436486eb03a210a2003c27d0dea16cc94d8af90b661c4c94d800716a1060e11a8419002d001e21a8183071a001c2d987130a8e1a3c4a68073080e39bc50741838b664a6c4ed85b304fa1b24003929b0dd60604a39416f901e060a003c0070b661c4c94d849c800f16cc389854704fa1bd494d81df16a22be421a81e70cd217e4003841302de0864306828e83cf09f40ef86f12035077e51085b325361c4c5a8827d0dea2be433485b3253609f437a871315f22d443aa8547291a0a0c0ef80170cea07e40f893190865077e26d8641238a36820eec5b3036907468fa88af050e0c9a0e5c229036b075436486d3250d007e00f81b48393007c9c741c3803e122a0dcc01f1cd1002e00f800a8327007c3a44191803e49420c6c01f2491060e00f8790806f19a401b418183722fa41808b5c8173231405c417d8dde19840a04167845e0b220a0c2f9218904fe4d68b14827b2ab40f18ae2827736042cb8cfa827335fc59d91311ac504de32a848e82331c5417f8be0822704cc196815729dd027e771809e82171a240f1897e81f3327413d8291210103d607a826104da434207acf2d220103ce7bc830e8107020c082912281b31c14add409fa48e0e443b2819b0a8a0b02046c40f0cdd022e1c980e1075e059c08981a5034e129ca698e3680a7022c5698afb0e5e058c37781d115f61cbc0438af101162b4c34181630dde22044678aff1daa014c04684f90b161d9c2c2859f076a2694766854715461bc41fc80d8811b021c578808b15a62bec57489d715fd022e20a805380a6213c56f8afb02c61a04194405380a6021c013405380a62ad41c9808b08da004c09c827f0b1e1a940b6845f07bd022e046827301162b7c57d872f02c61bbc340809f1f2a293204fc01315f61a041398ad31daa027c33d408d80a62ad4045808d04522bec340839115be1cbc34782bf012e03cc0098ad3287a20fca3f40f395be2bec3978163149a0c340c1831902be473a046c08b15be2bec3978163011a29343408c1a811b2bec0098ad30d06014c55a8391010e2bc4a468aa3011a0bb457f8ed50df6119475f839707a62ba2046c053156a5234551801315a61a3c1c8808715e22bec15e809715fe1bec76a943d1d7e20ec574916528b63812045ca7b02c6022c57d8a7b0d0a058c043872f0dde009c4278eee810f02340298ab51f0603d457480f315be213c04388470a1d03d62c48053156a1d541ad808d81e6023453d8ad3149a058c57d86830e5e51dc41f81e681e702340298ab50b2a07dc07986a508e2014c55a83931c3103ce57480f315be023409c8053156a07dc2ca839315a62bec07a8b0b0b3e383c7498afe81eb47848ad819306f220ea079c08d0272014c55a81f70b2a0e4c569875522b620ec42980f302be069409d82f5046e0912079c08d02722ba40298ab50eaa15c42cf813681630e4c3aa8958811b014c55a80898716253a043c16315f61a04377844715fd014e0298ae90e62058c043808915f61a0404691ff0d9e0c6436b86ef114a21ec44088cf15fe1f4468c9484811b004c20a884e8113021c3478afb0d02014c574873102c61bbc4948ad302722dbc39a888110ca20744498e4315ee062418091d113020e5c56289bb082208a411989490282213a043ca7b05fa2bec340805315d21cc40b183bb0dde022439a8ec1129245e440e87ed1002) (ReplayFast.packedGroup 6 0x39d201dc04f01b2138c9c28c6e80130134556803b001201242ab8ad6807701b401d818880db01b454e403b810e142404d848900ee0024024803b072601b402784e302c6198405d87231ba605f4539868f019202e426e8ae4817700243a9803b072601b41468b1515c9026e1358008810f0024024855b007600243a985ab159501b600480c7155a0136026816280bf194c027404d80be29cc02680090d4600ea026c05f14e62bac03b804f0076004c39686ef159600e4343804c80bf017c0364077802a0022036c28b004e00ea02fc00900761654575805f0c9e199c34482fd00760624572822f0d3209f406f82cb1126076409587e7071e278202fcd290011009611782f70dde2c02004c025001200ec5088251000e22cc3b5805f002601b467c8d47047e2eaa036caeb0d0200240128a11000e22cc3b582511a5d017e02f8009004a284400388ad1c7a00240128a11000e22dc40e88ad0fce00ec67c8c15185645641c7831d2925017e02f80250232002457583991a36305202fc009004a31145478bc905fa0e64575402580122bac128929b115e0094375923b088d0096347803b1bba00245758251253622cc3b5803b0026009405f8d46804b00245758251253622cc3b58025190235fa012c00915d6094494d88b30ed632043438b2f1b0a27d44fd88b510de00ec1dd8175006a01dc68a81b88013002401d8d8b15d61a5c0438d490d1e00946ee8d81077605241458a01175a017c6978893112a226c41e8845105e21bc01a8d6501362bdc03b804f02e203742e08449092614442d2806d0f39026e5758009007605246c5805f1a5e22448b2889510f2224c4428bad069e05ec66140778cd200b202fcbad001228043278655005a2bda012c02515d501363308f2e804b33ec6c58697004a330c37d805f0099009601280090076362c34b8cfb029240fc318868f110222f4467886502f62bdcb178bad0c9e2df2012c0090076362c34b8cfb029231ec1ca8a01045208cc11a88d5175a330c180831d010a2bdc2fc8cda8013305c01d8aeb207e362c34b8009004a000c67d82fd13aa1b0c32d40038756000a012c00915d6362c66186fb290a233c3fc8077182d002601d903f182e0e5c04d8003198631ec02c8bac8007009c06a80091be20e3c18e948d226607f40018169004a287204dc39727ce00ec1c7831d07020f1c60b8cfb05fa2bac6c58697010e07ac04d8af7010a2eb204dc707191d021e207804f010e00ec0098aeb0d1a10540138ddd19f635943768d8b0d2e305c396846e810f19845d640779a4a31ea01dc291007601dc043809b14e61a3c3a880bb15ae1644a1840bb82c6053c522409b80ee00ec04381630dde1d44344809b0abe104421c804f15ca194c2828aea813729140748acb01360a2c0a188a301760002074c0770076021c2ad8a45007601dc043828b082a228c0a1868d0b2603c455682fd0d12058c377875101e603a4a36864f078651ca079c0770076385c04340e9845225240798db080ef03dc00388ad0dd601dc71d8b3a80ef01dc00380e9115a1bac71d8d6281d316cc074912f02261534114894d009d03de0788a1081d32bac0ab80f1188a03a4619839b02aa2d9a074c2d3025101de0b1841500ed02fe34b86b880ef005c1148acb04a207c202fc301175900ee05f8139027600ec5d380f119ea058c02f91410aea08a4608820f1afe01dc6be405f81e233d43fc8815132e474201dcaeb0e5a048c09d8139017e03c409e86ef00be2dfc02c8be101d233dc01d8cf91c7621da074c0f1136e054a02fc31b0dde1bec39680f103c60e6c7fb810b26b209bc0d088d705d61fec098812d102e2064409867f0b46169402f8209045220148b2833d2076072434e86b3031a3f2c074825d01ee025c0af838d057e0b04141831482bf3e4c609413d81e231140de8b668277048c05f80f11866324c65e8b750dde271440a8e3b198104e60788631024602fc5088d8b198633ec6c0868103c61d845754123817e03c45948b0906022c8459d89a715d502fe5228aeb01e204e409e8163017e33ec5f08123072e33e4377872d01e21a0434b8d170d9e0c34093c159155502fe09c813d017e30446c081630dde2bac3968123072e35fc3408d23174d02fe0b186ef027204f4575872d01e20c740f1818b017e0e5c1cf839d2b5a32e40af8273024627f46c586810d2e38ec5dc817f0276233c36585f50bee04c409683050d360642091c31d19720a14ad690010d1e28841c6870302460d840f28f9323a6049c5ab40bf8d1e28840f1872d063a235c88886811b1636140e88667017d062e0f1818b078a205471d8c14831703c408c413d95d6058c39686890dde220440a80f1027a3cdc5564139831604a41698007115a1bac71d81590271062e575872d000e22b4375923b110103c60c582970c62014c0038aeb115e1cb407881db053210a4608429985320a5c029818b000e22b43188e3a8513085c6418288853302240ed829700a62bac396818b000e22bc3188c15023a351a0edc29700a62bac396818b000e22bc31881db0eaa061c14c818b03b6523414b8053000e22b43fc8aeb0e5a18c400b8229054e0cb472b88a3067e220214cd46318b9076e07882970c62062c0298007115a38ec6bf40f1853216f414b805315d61cb40c585b30536013c2a780f103b6)))) (q (q (ReplayFast.packedGroup 6 0x8e445687f900ee001c0c486eb1c762a3c11b8251047222ac401888d0a9643d48988135025e2c9c5a0834b20ba090418d822b01da064a03dc007006a09440c48239115a009c12886eb00f6220410f81f901e501ee3fc872d00f5021e12882cd036a3bd203bc2510dd608e44568077142602ea03bc251047222cc3b58875000e0624768808700ee004c2898d3d12ca34fa043ccbb196a196465b407784a208e44598875040a3b44003825103121c2c0a1836f1f22092c954893b1cba29fa003c03500b6001c018c31d0bf2060c0a8400780b6523418e892f0062001c00b80770dba059420c89c6800f1c2c13980db000e22b43fc8229049208c203bc70b011a005a018c03500b6009c18e948d226624bc009828502d2024c00b401b805e006c01887ca80df016c1c98035004e0c74053881f13e5016e385803514221d5c02d868f00de023c094858d286101be02d803505a601dc508868100de2cac6809131024d01de02d80351422001c45b881d03121a04aff87dd00df1a1c340870b0eae284400388ab22ca09fc00980091ab635342d091470de6405c40386931ada1ebc027405b9d5a28945088007115a1fe40c486eb13b6021a01ac05b082a00d403789db00b606243758077115a1fe4043c88100f71b4c3978c29208a3bd203bc251000e1c3c389840f0d9201da037c05b266e284400388ad04a203a402d93371422001c45680f7006a004c37587f105a6022471d8d7880b7021c050818300b61624050906f010e001c459876b006a062403786871d22013c0d68d0b00f63422050c03513ba021c047c007115a005c11481dc810f016c2c48a1120de005c9118a11040e021a02dc017045200d40c483c300b60284343808f2a5230f2047c687011d028665781c11ab5023e12881d480df001c45688851ab6355c46580a1060209cca468ce680b7001c45680350dd6016c71d8d5a80b71a1c094403580b601bc01a800914223ab40614035806a023c00b870b0146106405b817900b601bc1878a11031202041b9814302322fdc05e86030cde093ca8d8cdc81472534047c05700de284402d95112446320c49989c7190d01be02d86f30e5a09441c5894f18020b3202dc03504a24a6c45687f90d1e016c99b80170452395c047806f1df1023e128880b1df10226128814b081e013a02dc1891422060c18e838d00b603dc0448681014e207c559870b1422043c047408984a24a6c456872d1eb209445558ed11d0101be12482d302660cfa02dca1104a21bcc396812317fa0b3201ac1890112044c3478395022a39bc08e804f022a2844128929b115a016c091806f0a9a00d40514123a53622cc3b582770cb232040c18ce280df2844128929b11661dac42b8ce50f4a060c683405b822a284400b823504660e54114859502ea094494d88b7103a22cc3ed88ad10aa21143fc85bd04921a04343812b19ca01bc180808f2bfe0e7469a880b04e20e7c0ec805b001215342d384b0823b044c08a8a110112005c38581150c16065a089c0890312300479c408984a24a6c459876b0312022417c86890d810226207804f0026022420a868d0b2a0624123800904a24a6c45b881d115645944568855108a044c4e982b518162f941e2854d03b20e3c25841138226284419780090b52169c08e8277073225b418182f302dd0476089874704a24a6c459876b056a1afa089c251253622ac8b286f3290a0ad499c8be48113044c0448a108227103c2c48113016e106408c860329fe266208cc68d0b12183cb1786e30dba33f4100891e80b7016c0e1411389fe320c38493e1043628ca07bc40d01ed042e02b95130822020c64192231b2903de0ac8082811b023450c40f3843e079a011c023001103c62bf800881d31bac4408ef91459029e347838d063a08cc14292ad291a1242037c68f014e01ba06fc8d3001103563778b7c81631c2462886e8810f020c030870b009e28440c486630162021c0b180df03be158c30686630452035206fc60b00c103561f88ddd23de28ea043c1630106013c0c480610452198c04340b1809e018432e8083045215341e78087a3de2a6a041c0b100c20354641808308361012041c0d5082a020c04340d58e160dbc508841500c23e0c30584e304a2448a043c0610452058c1288713115a1fe482e808719aa078416640b1806a058c0588c0100c209440e540b18d1a28446ee853880c3005c03080130162009a05dc71b110102c650880b1002d01de027854d1d920b82030c017082a005c128804f016e1064030807701761cbc2a6871312a222b205dc04f04a202dc00b841900c201dc39786eb0176240c65d40bb809e094405b80170832018471f80778bf2284400b8251151e501c38788ad0ff201dc65b8ba11af2279c2ba8c0b266e088c56c886b00121c1427f8b8a80ef0944a03870f1156200c4598831115a21142a683f1164e2c3c18d850b0a2228bc27a84f3026a1124115825d03250186128870b0cde223450c85ef01762a3c38788b3115621d4401806100ee0fc45938b47161e2d0421091fd0e8e405a03bccb7174235c4768842080c31c2c3378205009e153416c807700c22e8205dc251111a2a8204dc58d0011021e36786f30dee0c9c61e40838dd6013c2a78d3b14ea2b3439686f30422047203bc1850e160dbc041406d8e061c9a026d11504ca) (q (ReplayFast.packedGroup 6 0xcac538812b02a6002456d87d715b90126029800d000601645648907023a2b64024854707761ff43ff876b10de06e202cc0530d1a013c1b48003001a2a6c0c481630dde044c04d873100b229c404982292282200439a80878d022b72001c053009e0da40b180030e5a1cc40438091025606241c9808d011e00240d4809714fa159c55240918006021c396800d1275021e02986d30da2058c7fd80488047122401181890e5e058c00692a914f203dc525402380a6013c0c4800d02861cbc02487230d1e01dc9548af50caa36da001c053009e0da4024872302c6021c00181330312024405183910d1e01dc05c80231236292432a90cb08b2138a011c0a30d1e0244091802300a6013c1b48a990d1e01dc56786fd02c60c6c27880490a8e1b6c2f88ad08047014c051868f024601242a386871fcd0026029875300461cf41c8804f011e00240d281a90dce0aa4acd40a3810e06240018027013d0246029808703121d4c0488245013f014c006804f06d2058c53f805914350246029808702c604cc2aa809b09e2014c0b1804f06d200341ea8a7f0636546c0c486ef02a64aa448d8a490caa1bf43ca408780a6013c1b480870d121a040488bdb00a619fc02481630a8e08b4600809b02250246029804f001a0124391867f20aa151c0b186810d0e0244116808d0286026c1b48ccb00ee09546a98119172d024602981630092151c048809b2a3a2134400832d0452024e029804f00921c8c3a9840f01990246029804f06d232aa043c0530092151c07a816280ef014c0278369001a0324029804f06d20314024400980a60234048875307aa023c0438103191202bc00480a301cd013e0298753009e003404f818915b60e2c063828d1535013e02982fb031203cc0b1813300a6024c006893b0092156c147809f04961d4c38087270c9e01dc0b186ef0a8e0254aeb8a370b421a3c82a809b05562904027878281e7014c3a98049012600340a1809f02c6151c06e8df90716031c162801104ba3c7448d40dd88ce3e3205fce1700a5027e75080528127014c04f81d90092151c087809301ba0454a338869108a03cc029809f001a07dc3a985ab2c02193c024809301ba04542d085472bae0764a33886d0ed602fc4339165018e0e4c69f823d05da0f941cb88891d4232d208ac053013e07dc0068ad901ba012404987532c02193c2a3922510921dac05f8aee81bb027c0fb8af300a6027c0fb800d0092043c04987532c02193c2d581d90a8e171c434884501e6350c06e8ea11da1024e0f981f71be2023404781030125027e0298753013e182cb00409f80a6043c09383930ea60034096811509c6027cb00812f9a1a18241078db500220ac40c4409f825a043c04f412d80a61d4c1c983e707d6049c087923700920d24094d3f5004d049e16d80528247014c3a98022809f1a1c440882d1126013c133823c823b09ac02941198caa09ea08bc2fb016d044e89d8052821f0bec029407994fe26ac50d8d9b00f2058a085c0db221d00de02986ff0e4e1cdc8d985f9006e113432482211fb503fe5f68bf0809b0044026895b1932036a04ac6ef02810246048809481ef08bc3f4816681e702ec91240f18c2a186473f801105d24fba06dd12301b639e2004c0af1b1e0022075ce011f46030c7d340b19c023e9c06d8f98801b00340294029805e0c8c8ef8217039a3ffa006c00d08221c042ab80b109ee2c0c2ab804901620dac11d400d8e02155c02480b10872199c2fc81170e6e1cec3a881d70836183c014800c8163014c2ab80eb0822199c1db804909ee106c20586031b2a00acad480b10b0e53ec11d873b005103ae029855700921c240ac84f71a521c940eb87370e721cec6c8840b215a00a48e9820a815b24cc3744095812a02ba050c2fd070e0e0c1398397062d027605d8fe68127022c004809301422392003c0f12231000e4ab800304d6001a001c12b015a045466784570ab6000c1c981f70b2a1d541b7809c815b04ac029855b03ee0e4c3aa80ad07d2333c26881f70b2a0e4c0d281cf0eaa254c07f84d7009226fa056cccf09a203fc3aa859503ee254ca9180ad01d6135a04ec3eb0e8603f4159809c81e344842b4902081db1c2402d40e9811603c2027c449009d036e221804e81b310fc02740c3888a013a05dc549009d02de330804e8013160400440af8b0a0022053c5790011028e23e8008814316dc00440938b720022047c16d001102362c78008811713fc004408983a2029a043c1ed011501be03786048107096c8ea407b8846083203bc143138101be17380ae80c33ae40274007800e213a029c00700a5016e18e86e8806b0c0464a40319f1609543029150802f1c1c01d93cd06860362003c035000e016c0188016800f001c0308017006a1c2c013816100dd018600b800702b2001c03081790216001a030c017000e056400b800700b60c74a46838b051205e200bc0070822020a003c163000e005c03b807b0d1e018411482510d0206d203dc68f00c208a41289407151e1c3c45687f9036a47bc1968cb703c204cc0098b2680c326ec0304077800e005c01a807700f60184547822904a203cc0da40778e5e005c003803504a21a040f7807700f725345b282150ba101de3858bfb1e0d005e003888d04a201ec03b8013002e08a404381e123de0b4a03bc251006a) (ReplayFast.packedGroup 6 0x104014860b00ae046c0628347043900e602180410052182c686800109be16ac0c481d31a6202ec0d940018052343402080d30066018421d8043021a02ac03284ab0296193c03e80010072286c04a8162808300a407e860b0c1203341c6936c805300a40068d0c80530104017801d0d1a332c01589c701a206b448f803312561cec0148185011603b2032c013015203340864061813e034c06880610d5a019a030c0c30261010e06985eb0066034c021843b013e00cc0698043238e10ec017802b003a01046f787371321010e080810901f6019404880610232010c096409180ca04c410c80c28087003439c873704f234344c88043095d019603280d302120034304801d005600bc4e38d0d01f600cc08c899f014e24cc37480f90122022a053c02f0345019604f80d301a20424080800d0c12182c00e802b005e271c68680fb020e033c019812303ea46dc2c9816107e600cc015801d014e015c08d80ac80af095c061827480870fdc02b860b0c0e04ec0068119015e0b8c20e946f025a266c24d873b0436022c1f98043000204ac12581490355018e0b98e9680ab0bbc032817300c50006003819301fe015408e812d0002003405a411d81fe0154000804f0a32411c28c8d1d0b5630ea07fc0590002001c0068193024604b405ac60301fd01f66d48dd102e6373202ac189009e00040068007024e0144ac180b71d2e452c0b9913d07ea0154030843b18ee454c0a4807d0aed015602a811d024e33442fc8946806b1ce439d80b48007000c01a404d800601320d9c003053d01b60018b5480a701b402941af800607ea0d6c28700a506a60018b6a827f04fc02941a58872014a0d0c003036d06060018180833f000c0d9419d80060a920cdc20f00a5065e24380528327000c4f4419180061d3a0c7c003128506368e580528317000c4a2418580063b5a0c1cb1d00a505fe00188a882fb000c717417b800632620bcc8c700a505c658a805282df000c20b416d86ba014a0b4c0030fe5059e351805282cb0e240294161800622620afc0030bb50566001893082af000c3d9415580063c4a0a9cf9300a505460018f1882973e5c02941498006568a0a0ca0300a504f6001861282773fac029413980064a2209ad4fb00a504c68d98052825f1574029412d8e4a014a093c71f00a5048e3a88052823b1c5c029411b8e06014a08cc70100a5045e37f8052822b000c47e411380062aaa087c0030629040e001820281f3000c0ff40f780062aa207ac003147903ce0018aae81d7000c55940e980062ada073c0031561037e335805281b7000c54a40cd80060c3a064c72300a5031e3958052818b1ca402940b180062d32041c00314d901ee0018d0880bf1c7402940518e42014a020d1bd00a500863368052802b4cec029400180a6005402980011f4e06bc0108f9902e615f47004021800600047d380211c020104062860b1ed2062413389431f09010602980010cce3e9a010c0532342034c33393be8003193c010800100f63e12010c64f1f3202c406c92331f450006063800300023da402b83f50042193c00393750c6a066c0758521031d000613480c70452193c9ba80830c7e01447ba80010412010402f40c78d6a3ea2041c3f526ea0034668405f80be020a020c041052643c203dc05300063e9c06386ff0bf201ec3228f7505be173c7008265031101ee001804f018e17e47d380211e7a0c3c07580b10d1e332c2928125254a14ac610807a818f014c00a8765000602c44a19372818b014c0d78173277e3e62061c00306d502be69480528147000c1b58006813b002458d409b871a021e00184910171001e0298015000e447c043809b221d021e0298003010e001c006809d1cf2011470b94fb0e721cec46088a8813b014c001809d000e447c061912326e60e9c06980e3099a385c8928203224241342df8576813b014c0038b1c810f000c043904d000e447c0b180bf001a050c14f8f8d0176291a04dc17319fe39e2043c0030136014a003c00300a6001c043809b9c2e07fa043c003000e46ac73c8189010e448c136826521d24ac4008408780a6000c003871d010e0e543058609033a067c48c82c0800f000c00680071f1a058c6e48dcb01361fcc04e864f03123cbc34092a6813b448c05b8188813748cc029800d000e026c00296010312021c476860b1a1a199c15882b70021026e003800d00a2026c08593852916021a04dc053001a1c743058087071a23b409740078136001c29082f50236416a003c053013a026c292947b0e021c9c39c80e9007a001a04ec0030136560c0c4800d044a027c04e80e501a6209418a80f8813f199c029409d88760034823409ba21e026c049c09305e9026eac180da8127014c38c825e81230fcca9b4087800606cc5d440778d0e027202cc55b00a5013e00a8052809302dc3438f2e801306240298015016e0124004873121e62b844818adc8093000c5558ad9010e02dc163402380a6000c70b8b128013014c06f800380a6000c006804f06d2058c37781891536016456486870012008c44f867310f2027c56e834f0d1e01dc56d400980a60034001804f00b22b241b48a9b0312058c3a98009045208bc5388add1bce083c04687d715b5002602981750312002408b80488013014c0278163001a000c02c8ac9121a0da454d81890aea))) (q (ReplayFast.packedGroup 6 0xc0c4816301d21cb40e24003800600044d580290186001c954872f0d0a058c117831d0016553c44080250db2205439d92bb036606942a391ba80174aa43978029028202dc025846e800f26ac125802905a224ea002c695026d000605f800b000a004408d8001013e001c29595ba8017001400891fb000f0014008824f013e001c002800b001a00440298737024217e409f812503d200aa005c01f0009001e0058005000e0064008800f06aa17e4008816b0001003e008811b0002003c295864c803300140058007013e004408d836119ae014c4da873702ae10dc0928a28800f0004003812f1b55001e002809f00160014003801102360d7c0004007800a001c000863f025e042a005c001025e001400880010016138c0d0819900be055c00c824f02f6006c371801d0a42084a00ecdab0015006e2cd8011212205bc011802680330004002800b0332017c00891fb0a56191a005c011000e001400080190216002c7e7852b23f5002e00c80070016042a00cc09f0009002e2908000800f000409780050022046c00081710bf2027c09f8737024a118c294802b0032170a002c001025e0014005931f020a001a005c02f000204bc006801b1bf200dc0178011003637e4000812f065e0074295852528f6385473d8e7700ba04440df814d096a49a40038b9b034202949f78e651c62002c73f401d800a0004097801d005e004400d8df9000204bc197803109c638c424484a5006637944588e14803b182c085401b80220014006801b295d00160178001025e0044021801d1cea00d40298e7d02161ce439d803109c603c471881a9094a001401e81a6806b0004049801d005e0004097800d1bf200d401bc88f1cfe0ef40034035805e0074000812f000e138c0bd817d033e3992017c007031201ac000812f001a0044052817b27de00d4185802f023e2fdc1298225017a0104447403580d600040978011023614ac291863917ee182c026403380020b9400285aa8063000400881c7027100be008811b00b6004446494e50c3d00ae006803a80471a4423b4021a48e00d40bf4011802202fc0c4801f000202dc003846702f6029404f8e7d12b643b41338b8d2129007e06f80368023000409780bf003e062400e8011017e00042d5803100be01344ad8409031e10ea00fc4e3000d00760008467000d004600680bf002205940008547016e007c53f828f000e05ec0b18169060243b42d78dbf00be027c524807901de007412a401f82ca050c00080b71f1e027c06e8df902c636cc0118095000e06740bd838d0d1e3dfc05c81ba802302fc0a180f9135605647ab400382d2058a000c1350e6e1cec008802b0002060c05c4001802200ac7c5818d017e003406681650066000c05d860b000200bc023806d0042439a000c63304aa46440004003802203340158f8b0006326c92f8c5480070634008802b052a44a406690eb0006007c05886972651007e066801121d606340158295225200cc37680030d660c0434c8b49003e2d2a019c00d017e03340c6811300660f648ab90ea80670034066818d0c9e000c3968689027a0182015c183007e00e4039802b002204d439d8737023200cc4ce403f826a1cdc008873b031a182c0c18086807300440c6803906aa14cc12c8075000d00e60c680110c66006c01581350e761cdc019816d01ca4efa019d4ed00de0d44913808b010e0e1c0d68ffe805700440c680e31bda00cc015811918ae1672019c0e10022060c12b402b802204640ad81831c0500460b28cff002206343058274802302fc0b280108007059400180bf002305ec003400383060624001807b00220c04875802100aa439a010c173000e4634732401180420632001c18d0042000c07280d1000e00ac2754003800600cc12b811b02f2031c102818121de43ac0108af3001a02ec7684003831200441208039018e046c00181b0807300fc0108189008a015c4c4864f001a02fc04c8af30072060415d868900c336f4a394057a4da001a01fc03f27de001a01fc18912b600fc0108055800e13049b94043a322001a01fc01101ae032c30e95b88073033439681811b7d00cea76825729ca046c58680c4805f3124003402b824604d2000c00101450076019802f0056283c0cb869101320e342558742800300e4000801d0bfa00cc015811b12660154096873713221ba401f806718d6133c6a78366807f015408d812d0e6e264400e8033005624cc01c85fd007e010a02ac01d006600ac499811b007217f404f843b01c600fc10e8042807f00e400e8033087631dc01f80e3023600040178397140e0224020808b02ba1cc405981450206067c0bb81631d5a065407a404382360d9c29986e880830224013403f8246178c2ca81ae8073010406680390002007403f803f031201c413180d900c500fe01c8041019a0074000807f0c1600fa020c0390002007403f85fd006600bc0158a0f014624cc1138281021e00fe02a8188807334343468991042a027c04d8d0d0d1a26440c480a300020934087864f03163ab43d14001800200740404001801a0002014c6ed0dde0272000c01d005600bc014804100c2034c06880331a1a182c304800109be00e409380690d5e009c0a38189023e223c05e40399a1a000426f84a1085616ac021803902c62b6401f828f0651010e06880cf00c2) (q (ReplayFast.packedGroup 5 0x27c57c872d02c6039c00c8188800f000c57c872d02c6062407383010002193c37790c514ed0016000809f00062bb4000809f0006039c0028001013e058c0c486ef00060c042d7800715f22924396801300922b3a003c0050002027c007864f02c6062400180cd1b8a025453b40058002027c00180bb001a2b6a001c0110006001c02780050012059c6f3808d01d21b340794009801a044c05d816701e5001e003800d02c6001408981330002003c001804f0c22050c004800b0d3203a2004c00d0022044c05d838d01e6237c07b8687029d001e07a80058312000c00381630dde0034008804f001200145278af315c2004c6f38ad500ee0232002c0110e5a0004327868f009e0c0402480052862292c2cd8ad0801300043278167060200145254007801a058c0c480030c221bbc0ba800902660004327800f02860c0400280071f0e05547d7869915f9001e37780010c9e0c040028afd001a00443778175001200043278301000a013c05d8aef0e5a1a6406a8187181d001634080168007062400680050006000432781630dde062c53e800714f1001600d8a7d02c6006c0c4822f0d1200140b187fd064e1b4ca3b40058ed6001457e401b8312004434c872d02c61bbc00d80010c9e33c46008b7c8037000432786990e5a058c377870d0105006637780488023004400040178e5e1a5444b400b840a3eba003c72d0d2e0302000c0af000e00043408afc800300340008007001643cc0c48301145a40d40a8801315aa013c024400b801a058c53e8689002e2a940c48003045e0c741c780250016028200bc00d14fa0bf45798ae11f6e009c527400b8e62023a003c00d0e5a00048798189009e02dc7978ead0002001c00690f315ba2bbc0058c0f0026050c07c92a902be3d84121804f0175002e491872d114a1dac016818915ea0c04a444007801a1cb487986970d02062402780b716f90006003800b071a045407480db03120c7407586970d0200b4027800101ce081405b8cff21a602141308e9c80170034041868901d21cb48798163114a1fac0c4822f03160b440e28003053a039c0958097071e002c09440158246061a003c32f000d00060f280008023049c000400f81920002005c09f0002002c0288015001a00040618011001e17e400c868f0336004c092801680330044013800e80230164005400f8016016407c400b8002030c0058117025a048c07c8013001e045c096812301f2003401081910d51003e0068117025a048c07c800b0e6e004c0a98235002d002e08b812d024603e408b812d0e6e06b2003c0c30001000e0b1828b0006062400382f7028603346d881c4800f) (ReplayFast.packedGroup 0 0x13c0028001013e000c0038009002a2b3a004c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38995 : (runProg 6 (evenMask 217) (s38995,get4 s38995 0) p38995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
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
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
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
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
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
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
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
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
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
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38995 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z7285 u40 40),(R u1 Z4 1)⟩,⟨Z808,Z4644,Z808,Z808⟩,⟨(R u65 Z1701 65),(R Z5264 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z6743 u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3795,(R Z7512 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1050,(R (R (R Z4786 u12 12) u76 76) u90 90),Z1050,Z1050⟩,⟨(R Z1920 u117 117),(R (R Z5399 u90 90) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6849,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4004 u12 12) u76 76),Z7728,(R u71 Z365 71)⟩,⟨(R u56 Z1200 56),(R (R Z4905 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5634 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6980,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4271 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5120 u84 84),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2344 u125 125),Z5821,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,Z7121,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3642,(R (R Z7357 u28 28) u40 40),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4708 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,(R Z5297 u127 127),Z1768,Z1768⟩,⟨Z2635,Z6762,Z2635,Z2635⟩⟩,⟨⟨Z270,Z3835,Z7566,Z270⟩,⟨Z1105,(R (R (R Z4809 u12 12) u76 76) u117 117),Z1105,Z1105⟩,⟨(R u98 Z1961 98),(R Z5453 u127 127),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2838,Z6885,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R Z7760 u28 28) u40 40),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z4958,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2217 107),Z5682,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3116,(R Z7022 u40 40),Z3116,Z3116⟩⟩,⟨⟨Z699,Z4352,Z699,Z699⟩,⟨Z1571,(R (R Z5153 u84 84) u117 117),Z1571,Z1571⟩,⟨Z2404,(R Z5868 u127 127),Z2404,Z2404⟩,⟨Z3424,Z7161,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z7421,(R u1 Z41 1)⟩,⟨Z926,(R (R Z4740 u12 12) u76 76),Z926,Z926⟩,⟨Z1827,(R Z5341 u90 90),Z1827,Z1827⟩,⟨Z2659,Z6799,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),Z3875,(R Z7613 u40 40),(R u7 Z306 7)⟩,⟨Z1128,(R (R Z4844 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u71 Z2010 71),(R Z5484 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),Z6904,(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4119 u127 127),Z7827,(R Z488 u76 76)⟩,⟨Z1368,(R Z5047 u117 117),Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z5715,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3209 126),Z7055,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4466 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5193 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6513 u40 40),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3469,Z7189,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R Z7479 u40 40),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R (R Z4761 u12 12) u76 76) u84 84),Z976,Z976⟩,⟨(R u98 Z1859 98),(R Z5368 u90 90),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u56 Z2685 56),(R Z6819 u28 28),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3974 u12 12) u76 76),(R Z7651 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z5601,Z2074,Z2074⟩,⟨(R u121 Z2957 121),Z6934,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4182 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R (R Z5076 u84 84) u90 90),Z1390,Z1390⟩,⟨Z2285,Z5763,Z2285,Z2285⟩,⟨Z3322,Z7080,Z3322,Z3322⟩⟩,⟨⟨Z773,(R Z4552 u127 127),Z773,Z773⟩,⟨Z1651,Z5239,Z1651,Z1651⟩,⟨Z2500,Z6719,Z2500,Z2500⟩,⟨Z3521,Z7241,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,Z7294,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4658 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5270,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨(R u114 (R u98 Z2598 98) 114),Z6747,(R u114 (R u98 Z2598 98) 114),(R u114 (R u98 Z2598 98) 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R Z7517 u40 40),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,(R Z5410 u90 90),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6864 u40 40),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4010 u12 12) u76 76),(R (R Z7736 u28 28) u40 40),(R u71 Z369 71)⟩,⟨Z1210,(R Z4913 u84 84),Z1210,Z1210⟩,⟨Z2136,(R Z5646 u127 127),Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6990,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z680,(R (R Z4298 u90 90) u117 117),Z680,Z680⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5128 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2377 126),(R Z5831 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z7126,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7383 u40 40),(R u65 Z28 65)⟩,⟨Z864,(R (R Z4718 u117 117) u127 127),Z864,Z864⟩,⟨(R Z1789 u43 43),(R (R Z5309 u117 117) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2644,Z6773,Z2644,Z2644⟩⟩,⟨⟨Z288,Z3854,(R Z7583 u40 40),Z288⟩,⟨Z1112,(R (R Z4827 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1966,Z5459,Z1966,Z1966⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6889,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4044 u12 12) u76 76),(R Z7765 u28 28),Z436⟩,⟨(R (R Z1311 u28 28) u30 30),Z4983,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2223 107),(R Z5689 u117 117),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z3120 u122 122),(R Z7027 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z703,Z4363,Z703,Z703⟩,⟨(R Z1579 u29 29),(R Z5167 u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2417,(R Z6011 u40 40),Z2417,Z2417⟩,⟨Z3430,(R Z7166 u40 40),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z7440,(R u65 Z64 65)⟩,⟨Z942,(R (R Z4746 u12 12) u76 76),Z942,Z942⟩,⟨(R (R Z1844 u34 34) u40 40),(R (R Z5348 u90 90) u117 117),(R (R Z1844 u34 34) u40 40),(R (R Z1844 u34 34) u40 40)⟩,⟨Z2663,Z6804,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z317 7),Z3879,(R Z7623 u40 40),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z4849 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z5490 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z6911,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4129 u84 84),(R Z7843 u40 40),(R (R Z492 u76 76) u90 90)⟩,⟨Z1373,(R (R Z5057 u84 84) u90 90),Z1373,Z1373⟩,⟨Z2253,Z5730,Z2253,Z2253⟩,⟨(R Z3232 u64 64),(R Z7063 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4496,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,(R Z5200 u90 90),Z1634,Z1634⟩,⟨Z2482,(R (R Z6549 u28 28) u40 40),Z2482,Z2482⟩,⟨Z3489,Z7195,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7486,(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),Z983,Z983⟩,⟨Z1863,(R Z5374 u90 90),Z1863,Z1863⟩,⟨(R u114 Z2695 114),Z6833,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z334,(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7692 u28 28) u40 40),Z334⟩,⟨(R u71 Z1174 71),(R (R Z4881 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z5609,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6948,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4187 u84 84) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1427,(R (R Z5081 u84 84) u90 90),Z1427,Z1427⟩,⟨Z2310,Z5769,Z2310,Z2310⟩,⟨Z3333,(R Z7090 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R Z780 u12 12),Z4582,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1656,(R Z5246 u127 127),Z1656,Z1656⟩,⟨Z2504,(R Z6726 u40 40),Z2504,Z2504⟩,⟨Z3530,(R Z7253 u28 28),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,Z7309,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4667,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5285,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2613,Z6751,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,(R (R Z7526 u28 28) u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R (R Z4797 u12 12) u76 76) u90 90),Z1082,Z1082⟩,⟨(R (R Z1949 u34 34) u46 46),(R (R Z5417 u90 90) u127 127),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u126 Z2818 126),Z6868,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4019 u12 12) u76 76),(R Z7750 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4919 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z5659 u117 117),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6999 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z685,(R Z4308 u90 90),Z685,Z685⟩,⟨(R u126 Z1541 126),(R Z5138 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R Z5843 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3388,(R Z7136 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,Z7400,(R u65 Z32 65)⟩,⟨(R Z887 u50 50),(R Z4731 u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u107 Z1796 107),(R Z5317 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2648,(R Z6783 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z293,Z3861,(R Z7590 u28 28),Z293⟩,⟨Z1116,(R (R Z4833 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1977,Z5465,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6894,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z457,Z4056,Z7780,Z457⟩,⟨Z1352,Z5007,Z1352,Z1352⟩,⟨(R u107 Z2228 107),(R Z5701 u127 127),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7039,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4422,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5173 u84 84),Z1584,Z1584⟩,⟨(R u107 Z2428 107),Z6127,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,Z7170,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3729,(R Z7450 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z964 u84 84),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z1848 98),(R Z5355 u90 90),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u56 Z2671 56),(R Z6808 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,Z7628,(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5502 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),Z6918,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4142 u84 84),(R Z7847 u40 40),(R (R Z517 u12 12) u43 43)⟩,⟨Z1378,(R Z5063 u84 84),Z1378,Z1378⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5737 u127 127),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3302 126),Z7068,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4523,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R (R Z5207 u90 90) u127 127),Z1640,Z1640⟩,⟨Z2488,(R Z6675 u40 40),Z2488,Z2488⟩,⟨Z3500,Z7208,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3763,(R Z7496 u40 40),(R Z162 u12 12)⟩,⟨(R Z996 u28 28),(R (R Z4774 u12 12) u76 76),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1879,(R Z5380 u90 90),Z1879,Z1879⟩,⟨Z2722,Z6838,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3984 u12 12) u76 76),Z7698,(R u7 Z339 7)⟩,⟨Z1187,(R (R Z4887 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6957,Z3018,Z3018⟩⟩,⟨⟨(R u93 Z644 93),(R Z4238 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5090 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2319 u46 46),(R Z5779 u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z794,Z4623,Z794,Z794⟩,⟨(R u1 Z1674 1),Z5251,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7338 u40 40),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4672 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5291 u127 127),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2623,Z6758,Z2623,Z2623⟩⟩,⟨⟨Z263,Z3830,Z7532,Z263⟩,⟨(R Z1100 u30 30),(R (R Z4802 u12 12) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,Z5444,Z1954,Z1954⟩,⟨(R u56 Z2830 56),(R Z6877 u40 40),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4024 u12 12) u76 76),(R (R Z7754 u28 28) u40 40),(R u65 Z418 65)⟩,⟨Z1235,(R Z4937 u90 90),Z1235,Z1235⟩,⟨(R u98 Z2177 98),(R Z5668 u117 117),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3105,(R Z7017 u40 40),Z3105,Z3105⟩⟩,⟨⟨Z690,Z4318,Z690,Z690⟩,⟨Z1558,(R Z5146 u84 84),Z1558,Z1558⟩,⟨(R u126 Z2393 126),(R (R Z5849 u117 117) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3413,(R Z7153 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7413 u28 28),(R u1 Z36 1)⟩,⟨Z917,(R (R (R Z4735 u12 12) u76 76) u90 90),Z917,Z917⟩,⟨(R u107 Z1808 107),(R (R Z5323 u90 90) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6793,Z2655,Z2655⟩⟩,⟨⟨Z297,Z3866,(R Z7594 u28 28),Z297⟩,⟨Z1124,(R (R Z4838 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u7 Z1995 7),Z5471,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),Z6898,(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4091,Z7821,(R Z462 u12 12)⟩,⟨Z1361,(R Z5020 u127 127),Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z5709,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),(R Z7048 u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4450,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1604 u127 127),(R (R Z5183 u84 84) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2440 107),(R Z6409 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7470,Z88⟩,⟨Z969,(R (R (R Z4756 u12 12) u76 76) u84 84),Z969,Z969⟩,⟨(R u98 Z1855 98),(R (R Z5362 u90 90) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2675,Z6814,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3895 u12 12) u76 76),Z7639,(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z4861 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,Z5590,Z2061,Z2061⟩,⟨(R u57 Z2947 57),Z6926,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4170 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1385,(R (R Z5069 u84 84) u117 117),Z1385,Z1385⟩,⟨(R u107 Z2273 107),(R Z5748 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3317,Z7075,Z3317,Z3317⟩⟩,⟨⟨Z758,(R Z4539 u117 117),Z758,Z758⟩,⟨Z1644,Z5215,Z1644,Z1644⟩,⟨Z2495,Z6715,Z2495,Z2495⟩,⟨Z3506,Z7220,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3787,Z7501,(R Z166 u12 12)⟩,⟨(R Z1044 u29 29),(R (R (R Z4780 u12 12) u76 76) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1899,(R (R Z5393 u90 90) u117 117),Z1899,Z1899⟩,⟨Z2741,(R (R Z6843 u28 28) u40 40),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3998 u12 12) u76 76),Z7716,(R u71 Z361 71)⟩,⟨(R u56 Z1195 56),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),(R Z5628 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),(R Z6966 u40 40),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z654,(R Z4251 u127 127),Z654,Z654⟩,⟨(R u93 Z1484 93),(R Z5097 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2332,(R (R Z5785 u117 117) u127 127),Z2332,Z2332⟩,⟨Z3355,Z7104,Z3355,Z3355⟩⟩,⟨⟨Z804,(R Z4635 u117 117),Z804,Z804⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5258,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6738 u28 28),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3564,Z7276,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7287,(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R Z4646 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 (R u98 Z2589 98) 114),Z6744,(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3801,Z7513,(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1051 93),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1921 u117 117),(R Z5401 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),Z6852,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4006 u12 12) u76 76),Z7729,(R u71 Z366 71)⟩,⟨(R u56 Z1201 56),(R Z4906 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5636,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),(R Z6982 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4274 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5125 u84 84),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2345 u125 125),(R Z5822 u127 127),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7122,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7360 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4715 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z5303 u117 117),Z1771,Z1771⟩,⟨Z2640,Z6764,Z2640,Z2640⟩⟩,⟨⟨Z272,Z3837,(R Z7568 u28 28),Z272⟩,⟨Z1106,(R (R Z4811 u12 12) u76 76),Z1106,Z1106⟩,⟨(R u98 Z1962 98),Z5454,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2840,Z6886,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R Z7761 u28 28) u40 40),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4959,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2219 107),(R Z5683 u117 117),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3117,Z7023,Z3117,Z3117⟩⟩,⟨⟨Z700,(R Z4355 u117 117),Z700,Z700⟩,⟨(R Z1574 u29 29),(R Z5155 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2409,(R (R Z5871 u117 117) u127 127),Z2409,Z2409⟩,⟨Z3425,(R Z7163 u40 40),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7427,(R u1 Z43 1)⟩,⟨Z928,(R (R Z4741 u12 12) u76 76),Z928,Z928⟩,⟨Z1828,(R Z5342 u90 90),Z1828,Z1828⟩,⟨Z2660,Z6800,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z314 7),Z3876,Z7614,(R u7 Z314 7)⟩,⟨Z1129,(R (R (R Z4845 u12 12) u76 76) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z5486,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2933 57),Z6906,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4122 u84 84),Z7830,(R (R Z489 u76 76) u90 90)⟩,⟨Z1369,(R Z5050 u127 127),Z1369,Z1369⟩,⟨(R u107 Z2240 107),(R Z5716 u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7056,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4467 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5196 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6515 u40 40),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R Z7481 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R (R (R Z4763 u12 12) u76 76) u84 84),Z977,Z977⟩,⟨(R u98 Z1860 98),(R (R Z5369 u90 90) u117 117),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2686,Z6822,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3975 u12 12) u76 76),(R Z7668 u40 40),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z4876 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z5603,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z6939,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,(R Z4183 u84 84),Z621,Z621⟩,⟨Z1391,(R (R Z5077 u84 84) u90 90),Z1391,Z1391⟩,⟨(R Z2294 u76 76),(R Z5764 u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3323,Z7082,Z3323,Z3323⟩⟩,⟨⟨Z774,Z4562,Z774,Z774⟩,⟨Z1652,Z5240,Z1652,Z1652⟩,⟨Z2501,Z6720,Z2501,Z2501⟩,⟨Z3524,(R Z7243 u40 40),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,Z7295,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4659 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z5273 u117 117),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R u114 (R u98 Z2602 98) 114),Z6748,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,Z7518,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z4792 u12 12) u76 76) u90 90),Z1076,Z1076⟩,⟨Z1934,(R (R Z5411 u90 90) u127 127),Z1934,Z1934⟩,⟨(R u62 Z2792 62),Z6865,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4011 u12 12) u76 76),(R Z7739 u28 28),(R u71 Z370 71)⟩,⟨Z1222,(R Z4914 u84 84),Z1222,Z1222⟩,⟨(R (R Z2157 u34 34) u46 46),(R (R Z5649 u117 117) u127 127),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3071,(R Z6994 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z681,(R (R Z4299 u90 90) u117 117),Z681,Z681⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5131 u84 84),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 Z2380 126),(R Z5833 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z7131 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R Z7390 u40 40),(R u65 Z29 65)⟩,⟨Z866,(R (R Z4719 u117 117) u127 127),Z866,Z866⟩,⟨(R Z1790 u43 43),(R Z5312 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2645,Z6779,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3858,Z7584,Z289⟩,⟨Z1113,(R (R Z4828 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u98 Z1968 98),(R Z5460 u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6890,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z440,(R (R (R Z4046 u12 12) u76 76) u127 127),(R Z7768 u28 28),Z440⟩,⟨(R Z1312 u28 28),(R Z4987 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2224 107),(R Z5692 u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3121 u122 122),(R Z7029 u40 40),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z704,Z4364,Z704,Z704⟩,⟨(R u93 Z1580 93),(R (R Z5168 u84 84) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2423 u43 43),Z6029,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3441,Z7167,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3713,(R Z7446 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨Z943,(R (R (R Z4747 u12 12) u76 76) u117 117),Z943,Z943⟩,⟨(R u98 Z1845 98),(R (R Z5351 u90 90) u127 127),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2664,Z6805,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z318 71),Z3880,(R Z7625 u40 40),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R (R Z4851 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5492,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z6912 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4130 u84 84),(R Z7844 u40 40),Z493⟩,⟨Z1374,(R Z5058 u84 84),Z1374,Z1374⟩,⟨Z2254,(R Z5731 u127 127),Z2254,Z2254⟩,⟨(R Z3233 u64 64),Z7064,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4508,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R Z5201 u90 90),Z1637,Z1637⟩,⟨Z2485,(R (R Z6551 u28 28) u40 40),Z2485,Z2485⟩,⟨Z3491,(R Z7197 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7490,Z141⟩,⟨Z986,(R (R (R Z4768 u12 12) u76 76) u90 90),Z986,Z986⟩,⟨Z1869,(R Z5375 u90 90),Z1869,Z1869⟩,⟨Z2700,(R Z6834 u40 40),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7693 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z5610,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,(R Z4191 u90 90),Z632,Z632⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2313,(R Z5770 u117 117),Z2313,Z2313⟩,⟨Z3335,Z7092,Z3335,Z3335⟩⟩,⟨⟨(R Z783 u12 12),Z4583,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1658,Z5247,Z1658,Z1658⟩,⟨Z2505,Z6727,Z2505,Z2505⟩,⟨Z3531,(R Z7254 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3614,Z7313,(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z4669 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5287,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2614,Z6753,Z2614,Z2614⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R Z7527 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),Z1088,Z1088⟩,⟨(R (R (R Z1950 u34 34) u40 40) u46 46),Z5435,(R (R (R Z1950 u34 34) u40 40) u46 46),(R (R (R Z1950 u34 34) u40 40) u46 46)⟩,⟨Z2825,Z6870,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4020 u12 12) u76 76),(R Z7751 u28 28),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),Z4922,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u98 Z2164 98),(R Z5662 u127 127),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7002,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z686,(R (R Z4310 u90 90) u127 127),Z686,Z686⟩,⟨(R u126 Z1542 126),(R Z5140 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),Z5845,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3390,Z7138,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3658,Z7404,(R u65 Z33 65)⟩,⟨(R u114 Z897 114),(R Z4732 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1797,(R Z5319 u90 90),Z1797,Z1797⟩,⟨Z2649,Z6786,Z2649,Z2649⟩⟩,⟨⟨Z294,Z3862,(R Z7591 u28 28),Z294⟩,⟨Z1118,(R (R (R Z4834 u12 12) u76 76) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2882 56),Z6895,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z459,(R Z4058 u90 90),(R Z7787 u40 40),Z459⟩,⟨Z1355,(R Z5008 u117 117),Z1355,Z1355⟩,⟨(R u107 Z2230 107),(R Z5703 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3181 62),Z7040,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4427,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,(R (R Z5174 u84 84) u117 117),Z1585,Z1585⟩,⟨Z2429,(R Z6131 u28 28),Z2429,Z2429⟩,⟨Z3447,Z7172,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7451 u28 28),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1849,(R Z5356 u90 90),Z1849,Z1849⟩,⟨(R u56 Z2672 56),Z6811,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,Z7632,(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R (R Z4857 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,(R Z5504 u117 117),Z2024,Z2024⟩,⟨(R u57 Z2944 57),Z6919,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4144 u84 84),(R Z7848 u40 40),(R (R Z518 u12 12) u43 43)⟩,⟨Z1379,(R Z5065 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2269 107),(R Z5743 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3303 126),Z7069,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4526,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,Z5210,Z1641,Z1641⟩,⟨Z2489,(R Z6683 u40 40),Z2489,Z2489⟩,⟨Z3501,(R Z7210 u40 40),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3764,Z7497,(R Z163 u12 12)⟩,⟨Z1023,(R (R Z4776 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1893,(R (R Z5381 u90 90) u127 127),Z1893,Z1893⟩,⟨Z2731,(R Z6839 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7713 u40 40),(R u7 Z340 7)⟩,⟨(R u56 Z1189 56),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2091 57),(R Z5616 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z647,(R Z4239 u117 117),Z647,Z647⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5091 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2320 u46 46),Z5781,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,Z7100,Z3351,Z3351⟩⟩,⟨⟨Z798,Z4624,Z798,Z798⟩,⟨(R u1 Z1675 1),(R Z5254 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2521 57),Z6734,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,(R Z7273 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7346,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4696 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5293,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2630,(R Z6759 u40 40),Z2630,Z2630⟩⟩,⟨⟨Z267,Z3831,(R Z7547 u40 40),Z267⟩,⟨(R Z1101 u30 30),(R (R Z4803 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u98 Z1955 98),Z5446,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u56 Z2833 56),Z6879,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4030 u12 12) u76 76),(R Z7755 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z4942 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u98 Z2180 98),Z5670,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3107,Z7018,Z3107,Z3107⟩⟩,⟨⟨Z692,Z4322,Z692,Z692⟩,⟨Z1560,(R Z5149 u84 84),Z1560,Z1560⟩,⟨(R u126 Z2394 126),(R Z5852 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,Z7155,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,Z7416,(R u1 Z37 1)⟩,⟨Z918,(R (R Z4736 u12 12) u76 76),Z918,Z918⟩,⟨Z1814,(R Z5325 u90 90),Z1814,Z1814⟩,⟨Z2656,Z6794,Z2656,Z2656⟩⟩,⟨⟨Z298,Z3868,(R Z7595 u28 28),Z298⟩,⟨Z1125,(R (R Z4839 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u7 Z1996 7),(R Z5472 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6899,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z473,Z4104,(R Z7823 u40 40),Z473⟩,⟨(R Z1363 u28 28),(R Z5032 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2236 107),Z5710,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3203 126),Z7050,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4452,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R (R Z5186 u84 84) u127 127),Z1606,Z1606⟩,⟨(R Z2451 u127 127),(R Z6411 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3455,Z7181,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,Z7472,(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R (R Z4757 u12 12) u76 76) u84 84),Z971,Z971⟩,⟨(R u98 Z1856 98),(R Z5363 u90 90),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2676,Z6816,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z327 71),Z3915,Z7641,(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z4863 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R Z5597 u127 127),Z2067,Z2067⟩,⟨(R u57 Z2948 57),(R Z6927 u40 40),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4172 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1387,(R Z5071 u84 84),Z1387,Z1387⟩,⟨(R u107 Z2274 107),(R (R Z5749 u117 117) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3318,(R Z7077 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z761,(R Z4540 u117 117),Z761,Z761⟩,⟨Z1646,(R Z5218 u117 117),Z1646,Z1646⟩,⟨Z2497,Z6716,Z2497,Z2497⟩,⟨Z3512,(R Z7222 u40 40),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3789,(R Z7502 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R (R Z4782 u12 12) u76 76),Z1046,Z1046⟩,⟨Z1902,(R Z5395 u90 90),Z1902,Z1902⟩,⟨Z2743,(R Z6845 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3999 u12 12) u76 76),(R Z7723 u40 40),(R u71 Z362 71)⟩,⟨Z1196,(R (R (R Z4899 u12 12) u76 76) u117 117),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z5630,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z6967,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,(R Z4262 u90 90),Z657,Z657⟩,⟨(R u93 Z1485 93),(R (R Z5098 u84 84) u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2334,(R Z5788 u127 127),Z2334,Z2334⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩,⟨⟨(R Z805 u76 76),(R Z4636 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5260,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6739,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3566,(R Z7278 u40 40),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z7288,(R u1 Z6 1)⟩,⟨(R Z810 u76 76),(R Z4647 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5267 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 (R u98 Z2592 98) 114),Z6745,(R u114 (R u98 Z2592 98) 114),(R u114 (R u98 Z2592 98) 114)⟩⟩,⟨⟨Z194,Z3803,Z7515,Z194⟩,⟨(R u93 Z1054 93),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1922 u117 117),(R (R Z5402 u90 90) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),Z6855,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4007 u12 12) u76 76),Z7732,(R u71 Z367 71)⟩,⟨(R u56 Z1202 56),(R Z4910 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2126 121),(R Z5637 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6985,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4283 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5126 u84 84) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2346 u125 125),(R Z5828 u117 117),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,(R Z7123 u40 40),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,Z7367,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4716 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),(R Z5306 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2642,Z6768,Z2642,Z2642⟩⟩,⟨⟨Z284,Z3839,(R Z7578 u28 28),Z284⟩,⟨Z1108,(R (R (R Z4812 u12 12) u76 76) u127 127),Z1108,Z1108⟩,⟨(R u98 Z1963 98),Z5456,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2842,Z6887,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4042 u12 12) u76 76),(R (R Z7762 u28 28) u40 40),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4961,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2220 107),Z5685,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3118 u122 122),Z7024,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z701,Z4361,Z701,Z701⟩,⟨(R Z1577 u29 29),(R (R Z5156 u84 84) u127 127),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2411,Z5977,Z2411,Z2411⟩,⟨Z3427,(R Z7164 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z7437,(R u65 Z62 65)⟩,⟨Z938,(R (R Z4743 u12 12) u76 76),Z938,Z938⟩,⟨Z1838,(R Z5344 u90 90),Z1838,Z1838⟩,⟨Z2661,(R Z6801 u40 40),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z315 7),Z3877,Z7615,(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z4847 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5487 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2935 57),(R Z6907 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4125 u84 84) u90 90),(R Z7835 u40 40),(R (R Z490 u76 76) u90 90)⟩,⟨Z1370,(R Z5052 u117 117),Z1370,Z1370⟩,⟨(R u107 Z2241 107),Z5725,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3230,(R Z7058 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z736 71),Z4474,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5197 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6519,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3471,(R Z7192 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,Z7483,(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z980,Z980⟩,⟨Z1861,(R Z5371 u90 90),Z1861,Z1861⟩,⟨(R Z2690 u50 50),(R Z6829 u28 28),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3976 u12 12) u76 76),(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z4878 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R Z5604 u117 117),Z2078,Z2078⟩,⟨(R u121 Z2962 121),(R Z6941 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4184 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1392,(R (R Z5078 u84 84) u90 90),Z1392,Z1392⟩,⟨Z2295,Z5766,Z2295,Z2295⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z778,(R Z4575 u117 117),Z778,Z778⟩,⟨Z1654,(R Z5243 u117 117),Z1654,Z1654⟩,⟨Z2502,(R Z6721 u28 28),Z2502,Z2502⟩,⟨Z3527,Z7244,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,Z7300,(R u1 Z14 1)⟩,⟨(R u1 Z819 1),Z4665,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u98 Z1749 98),Z5275,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u114 (R u98 Z2605 98) 114),Z6749,(R u114 (R u98 Z2605 98) 114),(R u114 (R u98 Z2605 98) 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,Z7520,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R (R (R Z4794 u12 12) u76 76) u90 90),Z1077,Z1077⟩,⟨(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R Z5413 u90 90) u117 117),(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R (R Z1945 u34 34) u40 40) u46 46)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6866,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z386,(R (R Z4012 u12 12) u76 76),(R Z7740 u28 28),Z386⟩,⟨(R Z1229 u84 84),(R Z4916 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2159 u46 46),Z5653,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3092 u64 64),(R (R Z6996 u28 28) u40 40),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z683,(R Z4306 u90 90),Z683,Z683⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5133 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 Z2382 126),(R (R Z5834 u117 117) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,(R (R Z7132 u28 28) u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R Z7391 u40 40),(R u65 Z30 65)⟩,⟨Z869,(R (R Z4720 u117 117) u127 127),Z869,Z869⟩,⟨(R Z1791 u43 43),(R Z5315 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2646,Z6780,Z2646,Z2646⟩⟩,⟨⟨Z290,Z3859,Z7586,Z290⟩,⟨Z1114,(R (R Z4830 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u98 Z1969 98),Z5462,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6891 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z446,(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7777 u40 40),Z446⟩,⟨(R (R Z1314 u28 28) u30 30),Z4991,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2225 107),(R Z5698 u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7031,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z705,(R Z4366 u127 127),Z705,Z705⟩,⟨(R u93 Z1581 93),(R Z5170 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2426 u43 43),Z6031,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3443,Z7168,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R (R Z7448 u28 28) u40 40),(R u65 Z66 65)⟩,⟨Z954,(R (R Z4749 u12 12) u76 76),Z954,Z954⟩,⟨(R u98 Z1846 98),(R Z5352 u90 90),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2665,Z6806,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R Z7626 u40 40),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z4852 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z5493 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6913,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4131 u84 84),(R Z7845 u40 40),(R Z514 u12 12)⟩,⟨Z1375,(R Z5060 u84 84),Z1375,Z1375⟩,⟨Z2256,(R Z5734 u117 117),Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z7065,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4510 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R (R Z5204 u90 90) u117 117),Z1638,Z1638⟩,⟨Z2486,(R Z6635 u40 40),Z2486,Z2486⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z157,Z3761,(R Z7491 u28 28),Z157⟩,⟨Z989,(R (R Z4771 u12 12) u76 76),Z989,Z989⟩,⟨Z1871,(R Z5377 u90 90),Z1871,Z1871⟩,⟨(R u114 Z2706 114),Z6835,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z3982 u12 12) u76 76),(R Z7695 u28 28),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z4884 u12 12) u76 76),Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z5612,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6954 u40 40),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u93 Z635 93),Z4201,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2316 u46 46),Z5772,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,Z7093,Z3337,Z3337⟩⟩,⟨⟨Z787,(R Z4587 u127 127),Z787,Z787⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨Z2506,Z6731,Z2506,Z2506⟩,⟨Z3534,(R Z7255 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4670 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z5288 u117 117),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R Z7529 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4800 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u98 Z1951 98),(R Z5442 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u56 Z2826 56),(R Z6874 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4022 u12 12) u76 76),(R Z7752 u28 28),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z4926,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u98 Z2171 98),Z5664,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3102,Z7003,Z3102,Z3102⟩⟩,⟨⟨Z687,(R (R Z4311 u90 90) u127 127),Z687,Z687⟩,⟨(R u126 Z1546 126),(R Z5141 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),(R Z5846 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3395,Z7143,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7406 u40 40),(R u65 Z34 65)⟩,⟨(R u114 Z909 114),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u107 Z1799 107),(R Z5320 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,(R Z6788 u40 40),Z2651,Z2651⟩⟩,⟨⟨Z295,Z3863,(R (R Z7592 u28 28) u40 40),Z295⟩,⟨Z1121,(R (R Z4836 u12 12) u76 76),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5468,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2885 56),(R Z6896 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z460,Z4076,Z7792,Z460⟩,⟨Z1358,(R Z5011 u127 127),Z1358,Z1358⟩,⟨(R u107 Z2232 107),(R (R Z5704 u117 117) u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7042,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4437,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1590 93),(R Z5176 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2432 107),(R Z6151 u40 40),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3451,Z7173,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3735,Z7454,(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z967 u84 84),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1850,(R (R Z5359 u90 90) u117 117),Z1850,Z1850⟩,⟨(R u56 Z2673 56),Z6812,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R Z7633 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R (R Z5505 u117 117) u127 127),Z2057,Z2057⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4147 u84 84),Z7849,(R Z519 u43 43)⟩,⟨Z1381,(R Z5066 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2270 107),Z5745,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3306 126),Z7070,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4528,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,Z5211,Z1642,Z1642⟩,⟨Z2490,Z6713,Z2490,Z2490⟩,⟨Z3503,Z7211,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z164,Z3784,Z7499,Z164⟩,⟨Z1024,(R (R Z4777 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1894,(R Z5390 u90 90),Z1894,Z1894⟩,⟨Z2735,(R Z6841 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z3988 u12 12) u76 76) u90 90),Z7714,(R u7 Z342 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2093 57),Z5625,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3020 57),Z6964,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,Z4247,Z652,Z652⟩,⟨(R u93 Z1476 93),(R Z5094 u84 84),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2326,(R Z5782 u127 127),Z2326,Z2326⟩,⟨Z3352,(R Z7102 u40 40),Z3352,Z3352⟩⟩,⟨⟨Z799,(R Z4633 u117 117),Z799,Z799⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5256,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2524 57),Z6735,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z7274,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7348 u40 40),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4702,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1760 98),(R Z5294 u117 117),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2632,Z6760,Z2632,Z2632⟩⟩,⟨⟨Z268,Z3832,(R Z7557 u40 40),Z268⟩,⟨(R Z1102 u30 30),(R (R Z4805 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u98 Z1956 98),Z5447,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 Z2834 56),Z6883,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4031 u12 12) u76 76),(R Z7757 u28 28),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4954,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2185 u122 122),(R Z5671 u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3114,Z7019,Z3114,Z3114⟩⟩,⟨⟨Z693,Z4338,Z693,Z693⟩,⟨Z1562,(R Z5150 u84 84),Z1562,Z1562⟩,⟨Z2396,(R Z5864 u117 117),Z2396,Z2396⟩,⟨Z3418,(R Z7158 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R Z7418 u40 40),(R u1 Z38 1)⟩,⟨Z919,(R (R Z4738 u12 12) u76 76),Z919,Z919⟩,⟨Z1818,(R (R Z5326 u90 90) u127 127),Z1818,Z1818⟩,⟨Z2657,Z6795,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z3873,(R Z7596 u28 28),(R u7 Z304 7)⟩,⟨Z1126,(R (R Z4841 u12 12) u76 76),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z5481,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),Z6900,(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩⟩,⟨⟨Z484,(R Z4107 u117 117),(R Z7825 u40 40),Z484⟩,⟨(R Z1364 u28 28),Z5034,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2237 107),Z5712,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3207 126),Z7051,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4455 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5188 u84 84) u117 117),Z1614,Z1614⟩,⟨Z2454,(R Z6493 u28 28),Z2454,Z2454⟩,⟨Z3456,(R Z7183 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R Z7474 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R (R Z4758 u12 12) u76 76) u84 84),Z973,Z973⟩,⟨(R u98 Z1857 98),(R Z5365 u90 90),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2683 56),Z6817,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3923,(R Z7648 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z5598,Z2069,Z2069⟩,⟨(R u121 Z2955 121),Z6932,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4175 u84 84) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1388,(R (R Z5072 u84 84) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2276 107),(R Z5752 u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3319,Z7078,Z3319,Z3319⟩⟩,⟨⟨Z762,(R Z4550 u127 127),Z762,Z762⟩,⟨Z1649,Z5220,Z1649,Z1649⟩,⟨Z2498,Z6717,Z2498,Z2498⟩,⟨Z3517,Z7223,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3792,Z7505,(R Z189 u76 76)⟩,⟨(R Z1047 u29 29),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1908,(R (R Z5396 u90 90) u127 127),Z1908,Z1908⟩,⟨Z2744,(R Z6846 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4000 u12 12) u76 76),(R Z7726 u40 40),(R u71 Z363 71)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2119 121),(R Z5631 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z6972 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,(R Z4263 u90 90),Z663,Z663⟩,⟨(R u93 Z1487 93),(R Z5117 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨Z3359,Z7116,Z3359,Z3359⟩⟩,⟨⟨(R Z806 u76 76),Z4641,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1698 65),Z5261,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6741,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3568,(R Z7283 u40 40),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7293,(R u1 Z7 1)⟩,⟨Z811,(R Z4648 u127 127),Z811,Z811⟩,⟨(R u114 (R u98 Z1741 98) 114),Z5269,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R u114 (R u98 Z2596 98) 114),Z6746,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,Z7516,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1060 93),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1923 u117 117),(R (R Z5408 u90 90) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6863,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4009 u12 12) u76 76),(R Z7734 u28 28),(R u71 Z368 71)⟩,⟨Z1203,(R Z4911 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5643 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6988,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,(R Z4286 u90 90),Z679,Z679⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5127 u84 84),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2347 u125 125),Z5830,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7124,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R Z7378 u40 40),(R u65 Z27 65)⟩,⟨Z859,(R (R Z4717 u117 117) u127 127),Z859,Z859⟩,⟨Z1788,(R Z5308 u117 117),Z1788,Z1788⟩,⟨Z2643,Z6772,Z2643,Z2643⟩⟩,⟨⟨Z287,Z3840,Z7581,Z287⟩,⟨Z1109,(R (R Z4826 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1965,Z5457,Z1965,Z1965⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6888,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4043 u12 12) u76 76),(R Z7764 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4962 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2222 107),(R Z5686 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3119 u122 122),Z7026,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z702,Z4362,Z702,Z702⟩,⟨Z1578,(R Z5165 u84 84),Z1578,Z1578⟩,⟨Z2415,Z6001,Z2415,Z2415⟩,⟨Z3428,(R Z7165 u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R Z7439 u40 40),(R u65 Z63 65)⟩,⟨Z940,(R (R Z4744 u12 12) u76 76),Z940,Z940⟩,⟨(R (R Z1839 u34 34) u40 40),(R Z5345 u90 90),(R (R Z1839 u34 34) u40 40),(R (R Z1839 u34 34) u40 40)⟩,⟨Z2662,Z6802,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z316 7),Z3878,Z7616,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z5489,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2936 57),Z6910,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4127 u84 84) u90 90),Z7837,(R Z491 u90 90)⟩,⟨Z1372,(R (R Z5053 u117 117) u127 127),Z1372,Z1372⟩,⟨Z2242,(R Z5728 u117 117),Z2242,Z2242⟩,⟨Z3231,Z7061,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z739 71),Z4494,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,(R Z5198 u90 90),Z1633,Z1633⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6529,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3472,Z7193,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z7484,(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R (R Z4766 u12 12) u76 76) u84 84),Z982,Z982⟩,⟨Z1862,(R (R Z5372 u90 90) u127 127),Z1862,Z1862⟩,⟨(R u114 Z2694 114),Z6832,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7690 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z5607 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),Z6942,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4186 u84 84) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1393,(R (R Z5080 u84 84) u90 90),Z1393,Z1393⟩,⟨Z2306,(R Z5767 u127 127),Z2306,Z2306⟩,⟨Z3328,(R Z7085 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z779 u12 12),(R Z4576 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1655,Z5245,Z1655,Z1655⟩,⟨Z2503,Z6724,Z2503,Z2503⟩,⟨Z3528,(R (R Z7252 u28 28) u40 40),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R Z7302 u40 40),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4666,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z5276 u127 127),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6750,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,Z7521,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),Z1079,Z1079⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6867,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z387,(R (R Z4018 u12 12) u76 76),(R (R Z7749 u28 28) u40 40),Z387⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4917 u84 84) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2161 u34 34) u46 46),Z5656,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6997 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z684,(R Z4307 u90 90),Z684,Z684⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5134 u84 84) u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u126 Z2384 126),(R Z5837 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3386,(R Z7135 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,Z7398,(R u65 Z31 65)⟩,⟨Z875,(R Z4730 u127 127),Z875,Z875⟩,⟨(R u107 Z1793 107),(R Z5316 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2647,Z6782,Z2647,Z2647⟩⟩,⟨⟨Z292,Z3860,(R Z7588 u28 28),Z292⟩,⟨Z1115,(R (R Z4831 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1974,(R Z5463 u127 127),Z1974,Z1974⟩,⟨(R (R Z2876 u120 120) u127 127),Z6892,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R Z4052 u84 84),Z7778,Z450⟩,⟨Z1341,(R Z4998 u117 117),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z5700,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7038,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4367 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1582 93),(R (R Z5171 u84 84) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2427 u43 43),(R Z6083 u40 40),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,Z7169,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z7449 u28 28),(R u65 Z67 65)⟩,⟨Z958,(R (R (R Z4750 u12 12) u76 76) u127 127),Z958,Z958⟩,⟨(R u98 Z1847 98),(R Z5353 u90 90),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2666,Z6807,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),Z3882,Z7627,(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z4854 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z5499 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z6914,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4138 u84 84),(R Z7846 u40 40),(R (R Z515 u12 12) u43 43)⟩,⟨Z1376,(R Z5062 u84 84),Z1376,Z1376⟩,⟨Z2259,Z5736,Z2259,Z2259⟩,⟨(R Z3235 u64 64),Z7066,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4511 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,(R Z5206 u90 90),Z1639,Z1639⟩,⟨Z2487,(R Z6673 u40 40),Z2487,Z2487⟩,⟨Z3498,Z7204,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3762,Z7494,Z160⟩,⟨(R Z992 u28 28),(R (R Z4772 u12 12) u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1874,(R (R Z5378 u90 90) u117 117),Z1874,Z1874⟩,⟨(R (R Z2717 u84 84) u120 120),Z6837,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3983 u12 12) u76 76),(R Z7696 u28 28),(R u7 Z337 7)⟩,⟨Z1184,(R (R (R Z4885 u12 12) u76 76) u117 117),Z1184,Z1184⟩,⟨Z2083,(R Z5613 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6955,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u93 Z641 93),Z4236,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),(R Z5773 u127 127),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩,⟨⟨Z788,Z4622,Z788,Z788⟩,⟨(R u1 Z1672 1),Z5250,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,⟨Z3545,Z7258,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7328,(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4671 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u98 Z1756 98),Z5290,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2620,Z6757,Z2620,Z2620⟩⟩,⟨⟨Z247,Z3829,(R Z7530 u28 28),Z247⟩,⟨(R Z1098 u30 30),(R (R Z4801 u12 12) u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1952,Z5443,Z1952,Z1952⟩,⟨(R u56 Z2827 56),(R Z6876 u40 40),(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4023 u12 12) u76 76),(R Z7753 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4933 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u98 Z2173 98),Z5665,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3104,Z7016,Z3104,Z3104⟩⟩,⟨⟨Z689,(R (R Z4312 u90 90) u127 127),Z689,Z689⟩,⟨Z1553,(R (R Z5144 u84 84) u117 117),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z5848 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,Z7152,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7412,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4734 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z5322 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2652,Z6789,Z2652,Z2652⟩⟩,⟨⟨Z296,Z3864,(R Z7593 u28 28),Z296⟩,⟨Z1123,(R (R (R Z4837 u12 12) u76 76) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1993 7),(R Z5469 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u56 Z2891 56),Z6897,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R Z461 u12 12),Z4079,Z7819,(R Z461 u12 12)⟩,⟨Z1359,(R Z5017 u117 117),Z1359,Z1359⟩,⟨(R u107 Z2233 107),(R Z5707 u127 127),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3201 126),Z7046,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4440,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),(R (R Z5177 u84 84) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2438 107),Z6163,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3737,(R Z7469 u40 40),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z968 u84 84),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,(R Z5361 u90 90),Z1854,Z1854⟩,⟨Z2674,(R Z6813 u40 40),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z325 71),Z3886,Z7636,(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z4860 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z5508 u127 127),Z2058,Z2058⟩,⟨(R u57 Z2946 57),Z6925,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,(R Z4162 u84 84),Z7850,Z531⟩,⟨Z1384,(R Z5068 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2271 107),(R Z5746 u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7072 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z754,(R Z4538 u117 117),Z754,Z754⟩,⟨Z1643,Z5214,Z1643,Z1643⟩,⟨Z2491,Z6714,Z2491,Z2491⟩,⟨Z3505,(R Z7217 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3786,Z7500,(R Z165 u12 12)⟩,⟨Z1030,(R (R Z4779 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1897,(R Z5392 u90 90),Z1897,Z1897⟩,⟨Z2740,(R Z6842 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R Z360 u40 40),(R (R Z3990 u12 12) u76 76),Z7715,(R Z360 u40 40)⟩,⟨Z1193,(R (R Z4896 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5627,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),Z6965,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z653,Z4248,Z653,Z653⟩,⟨(R u93 Z1481 93),(R Z5095 u84 84),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2328,(R Z5784 u117 117),Z2328,Z2328⟩,⟨Z3353,Z7103,Z3353,Z3353⟩⟩,⟨⟨Z800,(R Z4634 u117 117),Z800,Z800⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5257 u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u57 Z2525 57),Z6737,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3563,Z7275,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7349,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨Z2634,Z6761,Z2634,Z2634⟩⟩,⟨⟨Z269,Z3833,Z7561,Z269⟩,⟨Z1103,(R (R Z4806 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u98 Z1957 98),Z5452,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2836,Z6884,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4034 u12 12) u76 76) u117 117),(R (R Z7759 u28 28) u40 40),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z4955,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2216 107),Z5680,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3115,Z7020,Z3115,Z3115⟩⟩,⟨⟨Z695,Z4350,Z695,Z695⟩,⟨Z1563,(R Z5152 u84 84),Z1563,Z1563⟩,⟨Z2401,(R (R Z5865 u117 117) u127 127),Z2401,Z2401⟩,⟨Z3422,Z7160,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7419,(R u1 Z40 1)⟩,⟨Z922,(R (R Z4739 u12 12) u76 76),Z922,Z922⟩,⟨Z1826,(R Z5340 u90 90),Z1826,Z1826⟩,⟨Z2658,(R Z6796 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3874,Z7601,(R u7 Z305 7)⟩,⟨Z1127,(R (R Z4842 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u71 Z2007 71),Z5483,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6902,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4115,(R Z7826 u40 40),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1365 u28 28),(R Z5038 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2238 107),(R Z5713 u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3208 126),Z7054,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4462,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5192 u84 84) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6495 u28 28),Z2461,Z2461⟩,⟨Z3458,Z7185,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,Z7477,(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,(R (R (R Z4760 u12 12) u76 76) u84 84),Z974,Z974⟩,⟨(R u98 Z1858 98),(R Z5366 u90 90),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u56 Z2684 56),Z6818,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3973 u12 12) u76 76),(R Z7650 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z4866 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z5600,Z2071,Z2071⟩,⟨(R u121 Z2956 121),Z6933,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R (R Z4176 u84 84) u117 117),Z599,Z599⟩,⟨Z1389,(R (R Z5073 u84 84) u90 90),Z1389,Z1389⟩,⟨Z2280,Z5761,Z2280,Z2280⟩,⟨Z3321,Z7079,Z3321,Z3321⟩⟩,⟨⟨Z768,(R Z4551 u127 127),Z768,Z768⟩,⟨Z1650,Z5237,Z1650,Z1650⟩,⟨Z2499,Z6718,Z2499,Z2499⟩,⟨Z3519,(R Z7238 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3793,Z7510,(R Z190 u84 84)⟩,⟨(R Z1049 u29 29),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1919,(R Z5398 u90 90),Z1919,Z1919⟩,⟨Z2772,(R Z6847 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4002 u12 12) u76 76),Z7727,(R u71 Z364 71)⟩,⟨(R u56 Z1198 56),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5633,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),Z6976,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4266 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1490 93),(R Z5119 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2342 u125 125),(R Z5819 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z807 u76 76),Z4643,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6742,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7284 u40 40),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38995 ok38995)
