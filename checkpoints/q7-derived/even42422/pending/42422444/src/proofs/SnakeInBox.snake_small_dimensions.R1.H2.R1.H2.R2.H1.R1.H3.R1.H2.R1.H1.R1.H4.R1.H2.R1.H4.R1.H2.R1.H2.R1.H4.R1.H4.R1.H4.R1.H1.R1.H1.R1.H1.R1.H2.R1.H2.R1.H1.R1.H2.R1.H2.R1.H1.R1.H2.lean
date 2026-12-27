import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30684 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 57349) (lf 57349)) (node (lf 123705863938193) (lf 954857684640104492) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 8560009900915381501960) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 8781695102167609573408) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 109960827576454) (lf 94567060553772) (lf 109960827576454) (lf 109960827576454)) (node (lf 1417261) (lf 1008922871206674484) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (node (lf 1657385143260282928) (lf 1044936280029069354) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 14026940553) (lf 1106026) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 918844282260521032) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 720657310145576980) (lf 48933972254741) (lf 48933972254741)) (lf 3227907)) (node (node (lf 18143888236557) (lf 819749693805658152) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 936825696562053132) (lf 141300197744801) (lf 141300197744801)) (node (lf 12913153249393756454942) (lf 936849887629803542) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887))) (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 7822320301741961707564) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 7453232278088559411208) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 7305703376888051138596) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098442) (lf 900819990092513334) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 16643981364) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 7231844329804901122060) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 936845485422542896) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 10469310492) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 13422641224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 7305658332095684329492) (lf 16577716423) (lf 16577716423)) (lf 3211535)) (node (node (lf 103914654638229) (lf 426024) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 5460866824533992112136) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 6051252716781923729434) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342663))) (node (node (node (lf 4630618117) (lf 1105931) (lf 4630618117) (lf 4630618117)) (node (lf 56628540153895) (lf 1008900881645305900) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747652) (lf 936849886690279432) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 8781415882289246978086) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385031) (lf 1035937874518523976) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 8560081960708442816524) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 1044946176573243466) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 1237015) (lf 1237015)) (node (lf 104466222563498) (lf 126457528238156) (lf 104466222563498) (lf 104466222563498)) (node (lf 66526963769417) (lf 1071957876316946452) (lf 66526963769417) (lf 66526963769417)) (lf 3391773)) (node (node (lf 6375612447) (lf 954873077803057192) (lf 6375612447) (lf 6375612447)) (node (lf 11953868503918762827780) (lf 828743704423596040) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1153045214430625952) (lf 6494001599448057430048) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3244369))) (node (node (node (lf 73735) (lf 109960223064104) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 900825483422728244) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 8781587002582412951560) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 882796792335859750) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 14630838362) (lf 1140957193) (lf 1140957193)) (node (lf 11879678096) (lf 109964048269376) (lf 11879678096) (lf 11879678096)) (node (lf 941365585509941392) (lf 6272568606372032331796) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007707) (lf 999906875724726340) (lf 1007707) (lf 1007707))) (node (node (lf 5972959241) (lf 8486421093999130017820) (lf 5972959241) (lf 5972959241)) (node (lf 12953575583) (lf 123159932829786) (lf 12953575583) (lf 12953575583)) (node (lf 999920078253801626) (lf 828750302432985110) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162411)) (node (node (lf 14966841503) (lf 1035947767908483112) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 7010438362724686807048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906414757) (lf 1044936279357980704) (lf 15906414757) (lf 15906414757)) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 11543150636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 7674593222366639472676) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 221195) (lf 109960491499572) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 14227767348) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 8781316788803793485836) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 8781695107665167712298) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252833928) (lf 16644104312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 954873079279550536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308434414017740820) (lf 6125057704176870785044) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3482023)) (node (node (lf 1279039888305635348) (lf 981879282806915112) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115288670369) (lf 81372115566612) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195727) (lf 855766398478565398) (lf 123710025195727) (lf 123710025195727)) (lf 3473729))) (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 7822338316140471222316) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485877828) (lf 8781397851398063046664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755017) (lf 8560081973902582349860) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479126669) (lf 1116992772206690358) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707655931444491223180) (lf 7822320307239519846454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 7305649320498383061004) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 8781695110963702595632) (lf 1859763) (lf 1859763))) (node (node (lf 3557007381) (lf 7822194192156302082076) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 954875278302806092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830104774) (lf 8191102047635353419796) (lf 135254830104774) (lf 135254830104774)) (lf 3326223)) (node (node (lf 103914386137229) (lf 981884780365135912) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 6124949611188743929864) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 7674611231267590848538) (lf 123710025212113) (lf 123710025212113)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 819740903148535836) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1116987273641803820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249747592) (lf 855758701897170952) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 109412288176133265261412394) (lf 8560081975002093977638) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 81605370723245044590002182) (lf 13422878792) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 8265123229802647207990) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223437) (lf 936849886958714892) (lf 6510223437) (lf 6510223437)) (node (lf 2039929) (lf 1071971072872398928) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 100066027552796) (lf 12282159251) (lf 12282159251)) (node (lf 104465551409306) (lf 981901274113589332) (lf 104465551409306) (lf 104465551409306)) (node (lf 1794139) (lf 882786896731209748) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 4228112407) (lf 954875276826345512) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 7453151213295266594824) (lf 13758931139) (lf 13758931139)) (node (lf 1859779) (lf 8781397864592202580000) (lf 1859779) (lf 1859779)) (lf 3424597))) (node (node (node (lf 1122439) (lf 136348502523944) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 981894675969933364) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 5534689831825006821388) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040902862) (lf 891803991590617126) (lf 16040902862) (lf 16040902862))) (node (node (lf 2214731785) (lf 123152416636939) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 954868681233039424) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 7305586274501646270484) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 8560226107782356140102) (lf 2105565) (lf 2105565))) (node (node (lf 10404098780955983101962) (lf 954848890023739420) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356162593) (lf 136354072559706) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853205) (lf 6272631657866327261206) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 2214830097) (lf 1035951066443415592) (lf 2214830097) (lf 2214830097)) (node (lf 12027628456416746422278) (lf 675614716802023432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129757540286628) (lf 882793493800976416) (lf 129757540286628) (lf 129757540286628)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 1008911880453062800) (lf 819749697295401004) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57730333745223) (lf 738665111585325064) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726941383) (lf 6494019616045590200356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 123154362794036) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 1117012562409111604) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 675616915825278988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 101166881636400) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 819740897712603164) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 119860189937736) (lf 105015777091751) (lf 105015777091751)) (node (lf 120960574963908) (lf 7674584206371291693076) (lf 120960574963908) (lf 120960574963908)) (lf 3227913)) (node (node (lf 88521223397525) (lf 11543085096) (lf 88521223397525) (lf 88521223397525)) (node (lf 7121298999747529801888) (lf 101166881923120) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967070927) (lf 891795195497594902) (lf 14967070927) (lf 14967070927)) (lf 3195205))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 7305703361494888349704) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121032745) (lf 1044936279626416164) (lf 8121032745) (lf 8121032745))) (node (node (lf 112711552835717) (lf 900825487650652224) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 9150485880549023481910) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 828753600296828940) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 936856486981271620) (lf 958549) (lf 958549))) (node (node (lf 117108525670547) (lf 954848888547082268) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644513974) (lf 981896876067078220) (lf 16644513974) (lf 16644513974)) (node (lf 135254830006422) (lf 765693306419363860) (lf 135254830006422) (lf 135254830006422)) (lf 3424537)) (node (node (lf 8117414157133615939732) (lf 1116992771199516712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 630578720528236552) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490593) (lf 1044936278955327514) (lf 141302345490593) (lf 141302345490593)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 10469212171) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 918834384642424884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 7453376393276635529224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 909828290939273254) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 13691314252) (lf 1695889) (lf 1695889)) (node (lf 4362477613) (lf 9150593966940080570422) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573325) (lf 7674737324360576057356) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988130267224) (lf 1071984267011932264) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1543675913) (lf 864776897476165660) (lf 1543675913) (lf 1543675913)) (node (lf 12953559213) (lf 9150593983432754987092) (lf 12953559213) (lf 12953559213)) (node (lf 12765696388194831515674) (lf 8560199058696801173524) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162407)) (node (node (lf 10805829783) (lf 1117004865827602472) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 8559955857719852957704) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709731) (lf 7674638256163890004000) (lf 15906709731) (lf 15906709731)) (lf 3359067))) (node (node (node (lf 1122313) (lf 1138728) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 1117002666804314164) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12249124496039062568972) (lf 6124985642184786214924) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902862) (lf 999890383050309670) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436088337) (lf 15033524320) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 1008911876761583680) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 8781325800401094754324) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 1044946171204403274) (lf 1810621) (lf 1810621))) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926222913568) (lf 15033253984) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305037) (lf 828753600967917590) (lf 15101305037) (lf 15101305037)) (lf 3391797)) (node (node (lf 53330676293661) (lf 126450951569448) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 6051252706886319079432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 8560181050895361425440) (lf 61029942616135) (lf 61029942616135)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 864785693569187884) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 6494001586253917896712) (lf 57729796874309) (lf 57729796874309)) (node (lf 8781695141208057757862) (lf 765702102512386084) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 42334217805837) (lf 425991) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 15033172020) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465227) (lf 6051252709085342334988) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 882802289893998640) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 1008892084880736284) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 123158724870216) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960574849172) (lf 6494001592850987663380) (lf 120960574849172) (lf 120960574849172)) (lf 3244301)) (node (node (lf 103914386186389) (lf 116553870114856) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933327044768) (lf 936856482887630916) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690018385) (lf 936831191771381782) (lf 53332690018385) (lf 53332690018385)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 116559775957036) (lf 11611185315) (lf 11611185315)) (node (lf 128107132035269) (lf 8560081958509419560968) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 1071946878650351652) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 918834386655871030) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 8560054939110678544396) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1044943977549987910) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 10469408796) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819259563) (lf 1008918473831350348) (lf 12819259563) (lf 12819259563)) (node (lf 6510288981) (lf 8781442893991406600212) (lf 6510288981) (lf 6510288981)) (lf 3277083)) (node (node (lf 1302559) (lf 105560230330408) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 6051198663690790535176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714698912) (lf 6125057710773940551712) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 3489988619) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1035927976698888244) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043708269824413548682) (lf 8781541966586139164680) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 1044936279760633894) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695879) (lf 116555346771979) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 8781695091172493295628) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315186360) (lf 8191246189211708604484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5972877321) (lf 7822320292945868685340) (lf 5972877321) (lf 5972877321)) (node (lf 35738356211759) (lf 14227947604) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 1044916484390453268) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 12819095707) (lf 116555346772008) (lf 12819095707) (lf 12819095707)) (node (lf 14295867589) (lf 6124994647185017716744) (lf 14295867589) (lf 14295867589)) (node (lf 15235326117) (lf 882806692772347936) (lf 15235326117) (lf 15235326117)) (lf 3490139))) (node (node (node (lf 79174032212100) (lf 900814492534374444) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783114616842) (lf 1035940071326974004) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 130306155323595) (lf 7010429357724455305228) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449747505) (lf 828759099868315690) (lf 7449747505) (lf 7449747505))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 12885770304) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1728659) (lf 6051252713483388846100) (lf 1728659) (lf 1728659)) (node (lf 17248821441) (lf 8781695128555888640080) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 126454307012636) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389089) (lf 16643981418) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 7231916392896497319958) (lf 14832738461) (lf 14832738461)) (lf 3522869)) (node (node (lf 106113677910173) (lf 16643981352) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503794375) (lf 7231844327605877866504) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798886) (lf 8781587015776552484896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3506539) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 1008900880973856812) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 8781370829800298774536) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 6494001601647080685604) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 109960827576452) (lf 1116987274648551468) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131685) (lf 1035944469373550644) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 666609716570521612) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385142991847472) (lf 1071957877793341482) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 11879587985) (lf 868363) (lf 11879587985) (lf 11879587985)) (node (lf 11437260579116744491030) (lf 9150503904843137646664) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544308436063486623812) (lf 8191075026037589147668) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3252619)) (node (node (lf 15944730714125) (lf 900814488306286632) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 720657312494387220) (lf 106115557171377) (lf 106115557171377)) (node (lf 1576312652513787934) (lf 101165136805910) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8265042159511796252716) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 7674593206973476683784) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032807) (lf 7453277329477995986980) (lf 8121032807) (lf 8121032807))) (node (node (lf 86321394720901) (lf 1008906381149601846) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 7379562420672666271798) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 720652912099065868) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 999895880608448560) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 774704901304713244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 136352864600136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 7453232284685629177876) (lf 14966907031) (lf 14966907031)) (lf 3244303)) (node (node (lf 121506840682645) (lf 900819985864507432) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 5682227753418909384712) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 6125039693076896153626) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408201))) (node (node (node (lf 2483200005) (lf 774704906874748956) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 9150593961442522431532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936859236700815496) (lf 101164197281800) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 109960223342664) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 954863183674900534) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 882806691430170636) (lf 1712209) (lf 1712209)) (node (lf 2023655) (lf 114361558040656) (lf 2023655) (lf 2023655))) (node (node (lf 3691241495) (lf 8264961085922410414108) (lf 3691241495) (lf 3691241495)) (node (lf 104466222563482) (lf 1117004865827848268) (lf 104466222563482) (lf 104466222563482)) (node (lf 6510288969) (lf 855765298966937620) (lf 6510288969) (lf 6510288969)) (lf 3440925)) (node (node (lf 2080595991) (lf 1008916274136809512) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 7010429355525432049672) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 828753601639006240) (lf 1859683) (lf 1859683)) (lf 3260753))) (node (node (node (lf 188423) (lf 123154362794024) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 12885426228) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1044909887320686600) (lf 1679437) (lf 1679437)) (node (lf 7449960551) (lf 8781532975879558823974) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731789) (lf 14630469643) (lf 2214731789) (lf 2214731789)) (node (lf 105564995944592) (lf 8265060184905422045248) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322190992) (lf 6493929535256949604372) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007725) (lf 8781560015069509140550) (lf 1007725) (lf 1007725))) (node (node (lf 1261056276323024916) (lf 918820093004709916) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12819292319) (lf 126458467762266) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 7674566193072293806102) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195179)) (node (node (lf 1318945) (lf 119853881704488) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 7231799291609604079624) (lf 1630279) (lf 1630279)) (node (lf 129757943185604) (lf 1071957877122252832) (lf 129757943185604) (lf 129757943185604)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3408241) (lf 286731) (lf 286731)) (node (lf 1008911880453079196) (lf 7379517379178834346028) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852103) (lf 828752500516749320) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 747687704002871332) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 112159514787892) (lf 352267) (lf 352267)) (node (lf 11068532859376786292772) (lf 1008926169741606964) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898132676) (lf 6051207673089068548108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007735) (lf 882806693846089776) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 9150539933640156676168) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308436063486509076) (lf 6272631656766815633428) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3514795)) (node (node (lf 1279039888305635340) (lf 1008900880973791272) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197695665) (lf 936836691678330912) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195679) (lf 7305793441184017317910) (lf 123710025195679) (lf 123710025195679)) (lf 3506497))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485861384) (lf 6494019600652427411464) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500754985) (lf 8781442902787499622436) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552868493) (lf 1116992772475125814) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 8043681236124437119030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 7674584201973245181964) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1044939579503476798) (lf 1728691) (lf 1728691))) (node (node (lf 5704491029) (lf 819740897712701468) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 9150539935839179931724) (lf 136902151184567) (lf 136902151184567)) (node (lf 122059885166742) (lf 8560036929110215540756) (lf 122059885166742) (lf 122059885166742)) (lf 3227927)) (node (node (lf 121506572181645) (lf 1008906378532012072) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 6272523563778688778248) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212065) (lf 7674638252865355120666) (lf 123710025212065) (lf 123710025212065)) (lf 3195211))) (node (node (node (lf 10000343173) (lf 954848891969896476) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 11543593004) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249731208) (lf 7305793433487435923464) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 109412288167125515646877738) (lf 855785095410728998) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187979) (lf 13422362635) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 119858981978166) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 101164465717260) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543863466164312) (lf 127555697705048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282224791) (lf 7379562406379015110684) (lf 12282224791) (lf 12282224791)) (node (lf 1581245) (lf 119860995244116) (lf 1581245) (lf 1581245)) (node (lf 52232909840411) (lf 891794095985967124) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 6375596055) (lf 981896874993221672) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 7674512142180183867400) (lf 14295802051) (lf 14295802051)) (node (lf 1859747) (lf 828759099197227040) (lf 1859747) (lf 1859747)) (lf 3473749))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331929636) (lf 1008916274136809524) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388872717) (lf 5682263784414951669772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958118) (lf 8781541983078813581350) (lf 1958118) (lf 1958118))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 116561118134336) (lf 3557187603) (lf 3557187603)) (node (lf 6107603027) (lf 7453160227091591118868) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 999907975236354118) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 9150539909450900865052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028272) (lf 9150621011627589025888) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853197) (lf 6493992586751244533782) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 4362346525) (lf 123152416636968) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 8781325793804024987656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757942939812) (lf 8191237162221244547104) (lf 129757942939812) (lf 129757942939812)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 9150404810258172526636) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 8560027915313891016712) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 828755800930730020) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 123154631229492) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 14630469684) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 6051225687487578062860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007715) (lf 999900284157935664) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 864776894657396764) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8486511190180933402696) (lf 105015777091735) (lf 105015777091735)) (node (lf 120960574963860) (lf 738671708655091732) (lf 120960574963860) (lf 120960574963860)) (lf 3326217)) (node (node (lf 88521223397517) (lf 100059182432296) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 936845487771353136) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070879) (lf 8191246163922941165590) (lf 14967070879) (lf 14967070879)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 8265096202707324796972) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035271) (lf 7453277314084833198088) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 936838888352776228) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552966797) (lf 900825487919087680) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 7305658327697637818380) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 107764488273988) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 1035913683047710748) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 9150566957436944203852) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568218308758) (lf 8560054943508725055508) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3162395)) (node (node (lf 8117414157133615939724) (lf 12214255656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 7674755346455666966554) (lf 123709890896033) (lf 123709890896033)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 94567060045864) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375686) (lf 954863182198259764) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291179273090748661770) (lf 7674737322161552801800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742765) (lf 936849888703545382) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 13690830859) (lf 1302667) (lf 1302667)) (node (lf 3288702993) (lf 123157516910646) (lf 3288702993) (lf 3288702993)) (node (lf 123709085573321) (lf 999876089399148556) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956300009) (lf 1044939574134636606) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5972877333) (lf 9150449837458353291292) (lf 5972877333) (lf 5972877333)) (node (lf 12953559197) (lf 123159530176596) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 936830092259754004) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 12819112095) (lf 13690830888) (lf 12819112095) (lf 12819112095)) (node (lf 14295834821) (lf 8781316786604770230280) (lf 14295834821) (lf 14295834821)) (node (lf 15638225093) (lf 792721501253402656) (lf 15638225093) (lf 15638225093)) (lf 3391835))) (node (node (node (lf 4899282953) (lf 94567060111404) (lf 4899282953) (lf 4899282953)) (node (lf 1400875) (lf 13422362676) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 6272559594774731063308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040902862) (lf 1044926379995103270) (lf 16040902862) (lf 16040902862))) (node (node (lf 5436219409) (lf 126453166194790) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 9150593972437638709312) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 6051225691885624573972) (lf 14295916691) (lf 14295916691)) (node (lf 140753327849660) (lf 999913472794493008) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 10537361555) (lf 1008892085552283676) (lf 10537361555) (lf 10537361555)) (node (lf 106115691421873) (lf 136354475212896) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101304989) (lf 747680007421476886) (lf 15101304989) (lf 15101304989)) (lf 3424565)) (node (node (lf 6510092321) (lf 15435874344) (lf 6510092321) (lf 6510092321)) (node (lf 13490512067) (lf 6125039683181291503624) (lf 13490512067) (lf 13490512067)) (node (lf 61029942616103) (lf 8781541979780278698016) (lf 61029942616103) (lf 61029942616103)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 3422904355) (lf 9150449846254446313516) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 828753600028393480) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076843046387410583718) (lf 8560054952304818077732) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 80999653353768227677749252) (lf 1105972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 15435874356) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 6125039685380314759180) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 7674737344151785357360) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1035913683047612444) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 1035937872572366920) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 828753600833699860) (lf 14967005383) (lf 14967005383)) (lf 3293453)) (node (node (lf 121506572230805) (lf 123151745187880) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602263833815416992) (lf 114357464399952) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332690018337) (lf 999881586957287446) (lf 53332690018337) (lf 53332690018337)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 8265123224305089069100) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 8781442887394336833544) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 8781695104366632828964) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980976582794) (lf 954873081225707592) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 828759097855049740) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 1071965575314260038) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558232961156) (lf 7379517370382741323804) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819259547) (lf 9150593979034708475980) (lf 12819259547) (lf 12819259547)) (node (lf 66526426865737) (lf 936849887495585812) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 2214846491) (lf 1116998268757737512) (lf 2214846491) (lf 2214846491)) (node (lf 11953832472922519257092) (lf 6124985639985762959368) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153045214564941984) (lf 6493992592248802672672) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 100059182333959) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 100062672109620) (lf 57727112241189) (lf 57727112241189)) (node (lf 927853687049044106) (lf 909801897425715208) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941709) (lf 1071957877524906022) (lf 1941709) (lf 1941709))) (node (node (lf 1695903) (lf 1117009264881107028) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 7527172407557188288576) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 5903633724897170210836) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200477880) (lf 909834882774548548) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 2214764553) (lf 900805694495195164) (lf 2214764553) (lf 2214764553)) (node (lf 11732417495893667069982) (lf 136353669906516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 120410684874907) (lf 1071938082557329428) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 14966579355) (lf 1117009263874179112) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 6272568599774962565128) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709701) (lf 909828290536620064) (lf 15906709701) (lf 15906709701)) (lf 3539291))) (node (node (node (lf 900799099506311300) (lf 954857688062918700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 112157300195380) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724082829) (lf 7231790286609372577804) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047094321) (lf 7305703380186586021930) (lf 7047094321) (lf 7047094321))) (node (node (lf 14026940557) (lf 15436177510) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 136352327729216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569923) (lf 6125039689778361270292) (lf 14698569923) (lf 14698569923)) (node (lf 141303889002688) (lf 1044957166320730200) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8043492070650799079562) (lf 10469851164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744825) (lf 747672312786239496) (lf 141300197744825) (lf 141300197744825)) (node (lf 8265136760400524181660) (lf 7305703369191469744150) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359031)) (node (node (lf 123705863954589) (lf 819749693805723692) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503777987) (lf 7305631303900850290696) (lf 15503777987) (lf 15503777987)) (node (lf 108203214755541699262988326) (lf 999887084515426336) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 94565113954348) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 828753601907441700) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 116555346772020) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 8191020978444014092300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657384043480219696) (lf 882798991359115306) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14027071633) (lf 1138794) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 112163608428616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308436063486623764) (lf 8560009907512451268628) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3318163)) (node (node (lf 18143888187405) (lf 918828887084204072) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 101165002874900) (lf 106115557171361) (lf 106115557171361)) (node (lf 1576312102422429726) (lf 1044936278686892054) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3408193))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 900814490588217388) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 747672310840082440) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 7674638258362913259556) (lf 7047274569) (lf 7047274569))) (node (node (lf 112709673787525) (lf 1035927978913873974) (lf 112709673787525) (lf 112709673787525)) (node (lf 6936768500368374268044) (lf 105565330604086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 6493992581253686394892) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 1044931877553242160) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 8265096220299510841420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 7674593213570546450452) (lf 16577716375) (lf 16577716375)) (lf 3260687)) (node (node (lf 103914654638221) (lf 918834384642424872) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457250336) (lf 6493992588950267789338) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424585))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 1044936277747367944) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 109412288176133265261609034) (lf 7305703377987562766374) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 9150539923744552026166) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 891813890684928012) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 999913478834339920) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 8486322014807327686684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466222497946) (lf 13691076684) (lf 104466222497946) (lf 104466222497946)) (node (lf 8120967257) (lf 7453367392674450538516) (lf 8120967257) (lf 8120967257)) (lf 3490077)) (node (node (lf 4228112411) (lf 1117002666804314152) (lf 4228112411) (lf 4228112411)) (node (lf 13490495683) (lf 7231790284410349322248) (lf 13490495683) (lf 13490495683)) (node (lf 7181492323) (lf 747685504979615776) (lf 7181492323) (lf 7181492323)) (lf 3342673))) (node (node (node (lf 319495) (lf 126453166161960) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 918844280247222324) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 1071931485487562760) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 7453376409769309945894) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473613) (lf 14630871130) (lf 3288473613) (lf 3288473613)) (node (lf 12886352016) (lf 918839884214009920) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322158224) (lf 828744804740546580) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 208915397509228) (lf 936857580050448454) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1261056276323008520) (lf 9150503880653881835548) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105565935550622) (lf 1117012562409242714) (lf 105565935550622) (lf 105565935550622)) (node (lf 999919527894007962) (lf 720658409657204758) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260715)) (node (node (lf 53328528793629) (lf 1117012562409111592) (lf 53328528793629) (lf 53328528793629)) (node (lf 56629748359235) (lf 7305586267904576503816) (lf 56629748359235) (lf 56629748359235)) (node (lf 129757943185572) (lf 7305793446681575456800) (lf 129757943185572) (lf 129757943185572)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 7527091331768779194412) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874311) (lf 7305649318299359805448) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 8560036937906308562980) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 116557292929076) (lf 614411) (lf 614411)) (node (lf 11068532859376786292748) (lf 1035947767908483124) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8117504253868195217548) (lf 6272568601973985820684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 891813893100847152) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 6493992585651732906004) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 1279038238836817932) (lf 94565113888808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197695649) (lf 792723702625468452) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321423) (lf 882787996242837526) (lf 15101321423) (lf 15101321423)) (lf 3522881))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 918828889097732140) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614661) (lf 7305676339897124077576) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273269289) (lf 936849888569327652) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293049477) (lf 12214919222) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 8265042165009354391606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 738667310608580620) (lf 14027448523) (lf 14027448523)) (node (lf 135255098540210) (lf 891820490707484740) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5704687637) (lf 864776894657495068) (lf 5704687637) (lf 5704687637)) (node (lf 12886417590) (lf 116561923440716) (lf 12886417590) (lf 12886417590)) (node (lf 135254830104726) (lf 8781397857995132813332) (lf 135254830104726) (lf 135254830104726)) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 1035927976698888232) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 6493884492663606050824) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 936849887898239002) (lf 141302345490641) (lf 141302345490641)) (lf 3244363))) (node (node (node (lf 11074084997) (lf 1035913685531148316) (lf 11074084997) (lf 11074084997)) (node (lf 100066766635142) (lf 136350985551916) (lf 100066766635142) (lf 100066766635142)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 882806693175001126) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 1035940073810214988) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 8486511180285328752694) (lf 35737416605737) (lf 35737416605737)) (node (lf 101553310987325458780586000) (lf 1044936278015803404) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 130854232637528) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 819742003734659206) (lf 7822284264148849655836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548461) (lf 8486511196778003169364) (lf 1548461) (lf 1548461)) (node (lf 12765696389844703002698) (lf 7674755343157132083220) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3195173)) (node (node (lf 6375858207) (lf 1008918473160097832) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 666607517547266056) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 7231916398394055458848) (lf 15504007363) (lf 15504007363)) (lf 3490133))) (node (node (node (lf 1368199) (lf 1105960) (lf 1368199) (lf 1368199)) (node (lf 10920940888539839889416) (lf 1035937872303685684) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12249124497688531386436) (lf 5903624713299868942348) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040902862) (lf 8781559997477323096102) (lf 16040902862) (lf 16040902862))) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 9150566950839874437184) (lf 1499315) (lf 1499315)) (node (lf 1745107) (lf 7674521155976508391444) (lf 1745107) (lf 1745107)) (node (lf 1941725) (lf 1044943972181147718) (lf 1941725) (lf 1941725))) (node (node (lf 10404368998033136959498) (lf 116558702215196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 126458870415456) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853149) (lf 738672808166719510) (lf 14832853149) (lf 14832853149)) (lf 3522861)) (node (node (lf 6509830173) (lf 1117015860944044072) (lf 6509830173) (lf 6509830173)) (node (lf 12027736542807803314182) (lf 5903651732698609958920) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 8781532972581023940640) (lf 1892455) (lf 1892455)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 100067101294636) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 8781388844198808289288) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394310) (lf 7231889378995314442276) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1663115) (lf 9329000500) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 1035951066443415604) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 6125012663782550487052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 1044936280431722544) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 918820090991149084) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 1008916274808094792) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112082825364) (lf 8191093040436098662420) (lf 117112082825364) (lf 117112082825364)) (lf 3178765)) (node (node (lf 121506840682651) (lf 109955995041832) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933595545760) (lf 96765278355504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1008928926708908190) (lf 8560181045397803286550) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342661))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 954857686116761644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614601) (lf 7674638242969750470664) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 999889283538681892) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6346382602072256233604) (lf 1035933476740448320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 7822338321638029361206) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 7305676342096147333132) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1044942878038360132) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 85769020932124) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 119860458373196) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 792714904183635988) (lf 53332287332425) (lf 53332287332425)) (lf 3195163)) (node (node (lf 8117414155484147122316) (lf 1008911876090232872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 5682263782215928414216) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 8560226083593100328986) (lf 141302345375905) (lf 141302345375905)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 94560953106443) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 981884780365135924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 891787498916200456) (lf 120410416455883) (lf 120410416455883)) (node (lf 893005) (lf 101166210547750) (lf 893005) (lf 893005))) (node (node (lf 1695883) (lf 13691347020) (lf 1695883) (lf 1695883)) (node (lf 4362477609) (lf 126456051843126) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 1044912086343942156) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956185273) (lf 7674737355146901635140) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214780937) (lf 105563585773596) (lf 2214780937) (lf 2214780937)) (node (lf 12684992669) (lf 1035944469642133588) (lf 12684992669) (lf 12684992669)) (node (lf 122610379350171) (lf 8191291198819703324692) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 14966595743) (lf 1008922871206674472) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 5903633718300100444168) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638225061) (lf 8560081971703559094304) (lf 15638225061) (lf 15638225061)) (lf 3440987))) (node (node (node (lf 79791760605864921497911300) (lf 94561490010123) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994466657705893576714) (lf 981896874993221684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 6493920523659648335884) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944145) (lf 1071947978161979430) (lf 7449944145) (lf 7449944145))) (node (node (lf 9731940489) (lf 1117019160485757030) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 123158187999296) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 6125012668180596998164) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 1044949469739286608) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421857) (lf 15435907174) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832804045) (lf 6494019608349008805910) (lf 14832804045) (lf 14832804045)) (lf 3473717)) (node (node (lf 53330676293649) (lf 136347495776296) (lf 53330676293649) (lf 53330676293649)) (node (lf 13893181639) (lf 6493974564656153624584) (lf 13893181639) (lf 13893181639)) (node (lf 57731273252903) (lf 936836689329520672) (lf 57731273252903) (lf 57731273252903)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 105564659515436) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 7231871349203642138632) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 828759099465662500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 425995) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 136347495776308) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 6493974566855176880140) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 891809489148756016) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 85769020833820) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005335) (lf 7010510426915794632724) (lf 14967005335) (lf 14967005335)) (lf 3326221)) (node (node (lf 121506572230797) (lf 126450682724392) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1044949470611832912) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1044917583902081046) (lf 53332689952801) (lf 53332689952801)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 94569074278532) (lf 981879283881033772) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595131529) (lf 882806691161735176) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 828755801064947750) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980775231620) (lf 1008916276754251848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 7305703363693911605260) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 936859785516154954) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 7527091322972686172188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819194011) (lf 123158993305676) (lf 12819194011) (lf 12819194011)) (node (lf 5973385289) (lf 101165002588180) (lf 5973385289) (lf 5973385289)) (lf 3326235)) (node (node (lf 2214846487) (lf 12885426216) (lf 2214846487) (lf 2214846487)) (node (lf 11953868501719538221060) (lf 6272559592575707807752) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9445746397716005126304) (lf 828752502127362080) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 100059182333963) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1116992771199516724) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300426) (lf 936823495189987336) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941677) (lf 7305793449980110340134) (lf 1941677) (lf 1941677))) (node (node (lf 927828394321723526) (lf 14227767307) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105564995944592) (lf 8486403099391829803072) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322191048) (lf 6051207677487115059220) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905708339384) (lf 936856480538820676) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 5972959253) (lf 109961632350236) (lf 5972959253) (lf 5972959253)) (node (lf 1432179319744348190) (lf 1008926170412744794) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 999920078253867210) (lf 8781695095570539806740) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424553)) (node (node (lf 12819095703) (lf 14227767336) (lf 12819095703) (lf 12819095703)) (node (lf 13758931077) (lf 6493929528659879837704) (lf 13758931077) (lf 13758931077)) (node (lf 15906709669) (lf 936849888300892192) (lf 15906709669) (lf 15906709669)) (lf 3162463))) (node (node (node (lf 900799099506311300) (lf 1035922481355735084) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234467) (lf 1117004865827602484) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 7305577262904345001996) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657385143260479568) (lf 792726998811541546) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10805715081) (lf 136348770959466) (lf 10805715081) (lf 10805715081)) (node (lf 1387172460461588500) (lf 7822338331533634011208) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698569875) (lf 828750302298767380) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1071984262045827160) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 891787500862357512) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 7674638250666331865110) (lf 1826911) (lf 1826911)) (lf 3473719)) (node (node (lf 123708011454623) (lf 900814488306352172) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 7674566185375712411656) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777123) (lf 1044923081460219936) (lf 131407277777123) (lf 131407277777123)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 1116987273641361452) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259987013) (lf 6272631650169745866760) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288199) (lf 7305658340891777351716) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 106507) (lf 11543085067) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1117009263874179124) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 8559955859918876213260) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 8781541985277836836906) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 16643981319) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 8265096218100487585864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974708232082422267924) (lf 8781370836397368541204) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3350935)) (node (node (lf 10477894764999764770828) (lf 954857684640038952) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557105825) (lf 936830094608564244) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321435) (lf 1071957876451164182) (lf 15101321435) (lf 15101321435)) (lf 3440961))) (node (node (node (lf 1204363) (lf 3506553) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 109962706092076) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 8560036922513145774088) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274537) (lf 792723700276658212) (lf 7047274537) (lf 7047274537))) (node (node (lf 95118293082253) (lf 100064618692662) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486564) (lf 7527172402059630149686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 828752500785184780) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 1071953475720118320) (lf 1859795) (lf 1859795))) (node (node (lf 29139004465171) (lf 7527046286976412385308) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 8486457149184428113996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577519767) (lf 747678907909849108) (lf 16577519767) (lf 16577519767)) (lf 3293455)) (node (node (lf 121506840682637) (lf 954863182198259752) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 6051162634893771505672) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401054597152) (lf 828753601236353050) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 85770967089180) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 126455380754476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044945627757707400) (lf 1071957875511640072) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261609002) (lf 792724799788285990) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647215) (lf 1117002668079775816) (lf 647215) (lf 647215)) (node (lf 26941189365801) (lf 116560447045686) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436448841) (lf 909828289194442764) (lf 5436448841) (lf 5436448841)) (node (lf 2023607) (lf 1044949475108126800) (lf 2023607) (lf 2023607))) (node (node (lf 10671546515) (lf 819740901202378780) (lf 10671546515) (lf 10671546515)) (node (lf 103366039781530) (lf 136353133035596) (lf 103366039781530) (lf 103366039781530)) (node (lf 8120901705) (lf 7674728321559367811092) (lf 8120901705) (lf 8120901705)) (lf 3522845)) (node (node (lf 6375596059) (lf 13422362664) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 7305577260705321746440) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 8560036935707285307424) (lf 1892579) (lf 1892579)) (lf 3391829))) (node (node (node (lf 581639) (lf 9329000488) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 954873077803057204) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 8781695088973470040072) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 7674737338654227218470) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1035951068926492768) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 7010438369321756573716) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 8191291226307494019142) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 14630600794) (lf 1581121) (lf 1581121)) (node (lf 15101305051) (lf 8781370837496880168982) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 53330676293663) (lf 14630469672) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630151028807) (lf 7674521149379438624776) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558517031076) (lf 7674728328156437577760) (lf 127558517031076) (lf 127558517031076)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 1008911880453079184) (lf 8264961094718503436332) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 7453223270889304653832) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 8781397866791225835556) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 119856096297012) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 119853881704500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707800064226900869260) (lf 6493929530858903093260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 936849889374634032) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 85765396955164) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9150566955237920948296) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 7010501419716539875348) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 1279039888305586188) (lf 1116987273641295912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 141300197630113) (lf 101166881873968) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321375) (lf 7674737329858134196246) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147973) (lf 828759097586614280) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 101166076330020) (lf 8121032777) (lf 8121032777))) (node (node (lf 112710479093893) (lf 12214255627) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 900819988146356278) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 8560027917512914272268) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 909834889216999492) (lf 991349) (lf 991349))) (node (node (lf 46732801187861) (lf 900805692213329948) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 8486484170782192386124) (lf 136352328261814) (lf 136352328261814)) (node (lf 135254024700054) (lf 6494019607249497178132) (lf 135254024700054) (lf 135254024700054)) (lf 3408153)) (node (node (lf 8117288054694580748428) (lf 100062672109608) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 101165405241370) (lf 123710025113761) (lf 123710025113761)) (lf 3293515))) (node (node (node (lf 13221568645) (lf 85769020735499) (lf 13221568645) (lf 13221568645)) (node (lf 126455045701766) (lf 900819985864507444) (lf 126455045701766) (lf 126455045701766)) (node (lf 58829979623499) (lf 882780299661443080) (lf 58829979623499) (lf 58829979623499)) (node (lf 893035) (lf 891813892429758502) (lf 893035) (lf 893035))) (node (node (lf 1302673) (lf 112157300195339) (lf 1302673) (lf 1302673)) (node (lf 3288703017) (lf 1008906379203444790) (lf 3288703017) (lf 3288703017)) (node (lf 114912858317001) (lf 882782498684698636) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583256) (lf 1044957171689521246) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214780949) (lf 8486367050803601473564) (lf 2214780949) (lf 2214780949)) (node (lf 1548445) (lf 1008922871877861460) (lf 1548445) (lf 1548445)) (node (lf 12765696389844703002650) (lf 909808494495481876) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227941)) (node (node (lf 10805829787) (lf 112157300195368) (lf 10805829787) (lf 10805829787)) (node (lf 13758963909) (lf 8191020976244990836744) (lf 13758963909) (lf 13758963909)) (node (lf 15504007331) (lf 7305703374689027883040) (lf 15504007331) (lf 15504007331)) (lf 3539285))) (node (node (node (lf 1630343) (lf 327691) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929608) (lf 109958276907060) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12249124497688531386380) (lf 6051198665889813790732) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958094) (lf 936839987864404006) (lf 1958094) (lf 1958094))) (node (node (lf 3288604689) (lf 15033171979) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 119859653066816) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 675621313871790100) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 936859779073704010) (lf 1941693) (lf 1941693))) (node (node (lf 10671595675) (lf 119857237147676) (lf 10671595675) (lf 10671595675)) (node (lf 1441187619047604256) (lf 1117015860944126048) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 6494001593950499291158) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 53328528777233) (lf 15033172008) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736546106405347334) (lf 6493947543058389352456) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616163) (lf 891800693055733792) (lf 61029942616163) (lf 61029942616163)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 7379562415175108132908) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 6272640657369000624136) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394278) (lf 7305676355290286866468) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1155085) (lf 136348770959412) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1117015860944044084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 1071957878195994672) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 954848888546983964) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9150593976835685220424) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 8781388850795878055956) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195149)) (node (node (lf 86322065875085) (lf 112155286732840) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 114361558327376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843297) (lf 909809594007109654) (lf 1843297) (lf 1843297)) (lf 3162439))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 10773096719422698307588) (lf 9150539918246993887276) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147913) (lf 792708307113869320) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757367775272) (lf 1044925280483475492) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 7526974222789667537028) (lf 12886007872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8265060179407863906358) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 765688908372852748) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 936857586492899398) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1116978477548339228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819341483) (lf 8486511192379956658252) (lf 12819341483) (lf 12819341483)) (node (lf 66526963769429) (lf 8560081965106489327636) (lf 66526963769429) (lf 66526963769429)) (lf 3244315)) (node (node (lf 8117414157133615890572) (lf 1035933474257109032) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 5903624711100845686792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 8781587012478017601562) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440973))) (node (node (node (lf 11074183301) (lf 3489988615) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 1008906378532012084) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410282221763) (lf 8560181037701221892104) (lf 120410282221763) (lf 120410282221763)) (node (lf 892973) (lf 999900283486847014) (lf 892973) (lf 892973))) (node (node (lf 1302663) (lf 1008922873824018516) (lf 1302663) (lf 1302663)) (node (lf 3288670225) (lf 12214681654) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 1071933684510818316) (lf 114912724066449) (lf 114912724066449)) (node (lf 140754200477928) (lf 891820484265033796) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5972959255) (lf 7527172387765978988572) (lf 5972959255) (lf 5972959255)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 999880487445659668) (lf 121510733439131) (lf 121510733439131)) (lf 3260711)) (node (node (lf 10671579287) (lf 1035944469373550632) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 6051207670890045292552) (lf 13490495621) (lf 13490495621)) (node (lf 15906660549) (lf 8781442900588476366880) (lf 15906660549) (lf 15906660549)) (lf 3473755))) (node (node (node (lf 110510650499205) (lf 819749699241558060) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 1008918473160097844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301387) (lf 828743704692031500) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449944113) (lf 8781695105466144456742) (lf 7449944113) (lf 7449944113))) (node (node (lf 10805715085) (lf 1117019160754192486) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 126456722931776) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728707) (lf 8559982885914686996500) (lf 1728707) (lf 1728707)) (node (lf 17249018049) (lf 1071971067906162768) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 123155772080156) (lf 14698127515) (lf 14698127515)) (node (lf 106115691389105) (lf 136354877866086) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 765694405930991638) (lf 14832803997) (lf 14832803997)) (lf 3506485)) (node (node (lf 87046201075363972919820304) (lf 868392) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 828750301493461000) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 8560226086891635212320) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 7527172396562072010796) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 7305658325498614562824) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 7010555471708161441828) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 1138740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 868404) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 828750301761896460) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 8191246178216592326704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013756563) (lf 1116978477548240924) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1117002666804592712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 7231871355800711905300) (lf 14161600663) (lf 14161600663)) (lf 3162383)) (node (node (lf 88521223348365) (lf 136347495333928) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 130850138996824) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1071939182068957206) (lf 53332287299617) (lf 53332287299617)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 105562176487435) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 891813890416492552) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 7305676356389798494246) (lf 16712016073) (lf 16712016073))) (node (node (lf 385035) (lf 1008916277022687304) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 8265096208204882935862) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 792710506137124876) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 111063023157322) (lf 2040055) (lf 2040055))) (node (node (lf 116558702747780) (lf 7822239228152575868956) (lf 116558702747780) (lf 116558702747780)) (node (lf 12013887643) (lf 1035940071595622476) (lf 12013887643) (lf 12013887643)) (node (lf 8120901717) (lf 1044936278552674324) (lf 8120901717) (lf 8120901717)) (lf 3375389)) (node (node (lf 4228128799) (lf 918844280247222312) (lf 4228128799) (lf 4228128799)) (node (lf 11953868503918561476612) (lf 6493920521460625080328) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1153045214564843680) (lf 738678305724858400) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211601))) (node (node (node (lf 1105927) (lf 105562176487464) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 12214255668) (lf 57727649128487) (lf 57727649128487)) (node (lf 981896882577490058) (lf 8560226073697495678984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 7674728331454972461094) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 14630469639) (lf 1187857) (lf 1187857)) (node (lf 12886352044) (lf 900825485704495168) (lf 12886352044) (lf 12886352044)) (node (lf 8265082710607389065360) (lf 6124994653782087483412) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007723) (lf 8191291225207982391364) (lf 1007723) (lf 1007723))) (node (node (lf 5972860937) (lf 8265060165114212745244) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 9150593986731289870426) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867162) (lf 6493974572352735019030) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457321)) (node (node (lf 14966579351) (lf 1008926169741606952) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 828744803935240200) (lf 14295801989) (lf 14295801989)) (node (lf 15637979301) (lf 101165807894560) (lf 15637979301) (lf 15637979301)) (lf 3211615))) (node (node (node (lf 109960357789828) (lf 1035922481624170540) (lf 109960357789828) (lf 109960357789828)) (node (lf 94569476931722) (lf 13690830900) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 7453151215494289850380) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385143260479536) (lf 8560081977201117233194) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 11879456905) (lf 868359) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8486421118188385828936) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7674566191972782178324) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 18143888236565) (lf 94561490010152) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744817) (lf 936825696159399948) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913153249393756454942) (lf 792716003695263766) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 106113677893777) (lf 918828887084269612) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 720650713075810312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 1071944679627096096) (lf 128108608643271) (lf 128108608643271)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p30684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x365a3f2c5950f0313d42b143998fca1e021c8c3990dd60e423d8c7830f611cce38a882b0e6540c6010802d049940be04380e5051200fc04d474f90361d3c11b502d855a03e41724fdf80da074418b814c9ecf074406e4725809a3d9a064c0c90e4a201c3f185848b0316040648fdf0fc540ae39280c89f5701240348faaa05301347a150278cc62b5a812c43700f9408e0839021896203723a8c751013d3e660a680191f31020e0278082a03f1e5c3864815902a1e3c3c68370a03b118c2704fb79f6e03223b7c2b90edd406e08390188f5720b43d550198126037222ec09508b91c7e03080c90e3e20ac3868075000a206280bc103041140561c4820688c30254230501380da0372808c70f105a1e441dd500f88361332805c1c50112402a806c0d105c1402e08783010e55402601b809ea00f03441724ffb81d612847fd5003893201841d19002a00b0184801c40f07d51c8e39180c8a00312e43374fff81ee0372391c7230e2201d2394c72901913ff606782e09ff709a420a870380c21c0a7fcc2cf05a226f27fbc71f019120667d082448d3f20cc40c869e9feb015c09a4ff38c0a19ca7dbcfb7048d1dfe403877e9f5b004c0648fad0dfd1d9e3f287668f27206c3c94ff182223e8a3d0c7830f413fbe1bb82e49fdb067c7af473b8f021f9439d47518ea2032214bc053052e3fae10f823c8e431c840644fb3843a3eca7f4c7110e3109d604582749fcf0b341b84fd780d2012c7cc4fc780d23f5a542c10305c925a63e287830e391c6e3b387e50e350a6e04780f905363f1a49ac969150a04ac49a4969825204b44b44fe58d9a3f8e372881f106620c27f0c7750ebf20443af4fdf900e1c92367c6af09d614fc367470b8e161f32273c4e70b453f7611885e48fa720cc3e94fdb8c7217927ecc2d506d5208641188208e4f1c9c06447c790661f1a7ebc0ff1f7519a62f686689fab12cc3374fd3897e19ba7e8c4b301b91c1e07a87069f3f033c0698f9e80f301a403c8fcf81a219ba7d1c06b03ba3e8a7e6c0db0cdd1d8641587609f9708642fb82488eab206c3aa471190361c42395c0630e553c5635982f71f1e1b3203dc04b00f51c5e4168716902f1a7c3728f15102d3f263318b669f8f014c05a4fbf8116019410c8fbf04ee1d4c3b1c82d0ec53ede7db87549f8b080c1cd4fb580ca3efa3acc1bb0302032404e87518e3e20ac38a4707811e012405a47058f42032438387288dfb1d443ac86fd0e0a1c343cf8fb48f371c8c064470381921c7c39186fd0e061c343cd8fb59f6a01d27e1c81b0f353f063ac87e50f3d3efe10c82449f7b013479f4fbb809601e27dcc095095a03727dbc81b0e451cae06487230e061cac0a24fb5800e0faa7d9c06d0622093239cc8070e713e9e7d387509f6320ac3a8479790561e5a7d7c0c90e461c0c3cd83e88e6b032439a8fad905a1c827d5c0f500f13ea6088814c9f4f20ac3864fa58e0a1d623fec8330ff93e8e189814c9f431d6406487050e4d1dbe10c824285b30b64064876f10561c7a7cfc05101693e76036821d049901fe034807e901f19fc384c709101d3e6e00e803104793c860278f20905f20bc3724f9981fa01e27cbc3d30a210f361e685750a213e5611382290d593df61a985791ef91b3e28287cd0d9e1c2e38588268c531adc31486ca9f1f207c3b8c8330ee1169637285a51f1e20c27c9c6c10dee0cac36d4f91844600ca3bdc83d0ef53e3e41987e89e9f0be43b9c6e51e9e1dca3e8c6af0d9d1f2641187c88e7f1f4441e873e9f1b04141cd4f8b907a1f427c4c2030b813e1e1a1834505e609fa7c2c7431f07208c3b94f818af202a410081b29eff08b413f4f7d83fe02a40d94f7b86a61bca7bcc5750cb60f642454f778b42139e41088230fd5137626e80d109cd3dd62f18f738dda14427b8c019005e0f827b7c221043e0d1a7b6c3471ed7024c10f827e9ed3148c28d81229ecf01a407f80789ecb1ba4378856f041608240e983929ec7045409a4531875a14c27b0c095096a0eb42304f5f822204d27aecf5d18ba103462a4f5d9ea6317c2088c529eb70d341a34f59819e03442ca4f578d7e1b727aac3510de53d4e210840b18ad01ee03480fd00f51cb6403872c8c0f0ffc2ffc5ff0c0e1ab27a8c0d501b200ca7a7c8231069088e11082230d593d3635f86d69e9712fc06e4f498d421a9c2964f4781fa3d160e882089e8703f47a0c06900f11f7641587dc842315c424a420b8422033c1054f3f80d210fc03e4f3d8cbe1bca79dc5af1e7312c42724f3780d203fc03e4f3580d210f403e4f3382063cc61c482e48a63025425a84588a5714c4351852a9e5f16d42d986f29e5b16b42d486f29e5712c427280cf0b2916ae0ea820704121be42d586f29e5314b429586c31e4d3c7e04a83a71e3d3c9e257806f085a0e941ff4f2583aa16bc25885949e4701a4257843507fd3c860348101087601ea78fc475095a116278ec6e506d620c441987849e371ae42a286ce9e3315e43794f178dc2113c328854d0dca1f4478ac83d105d3c4e370865905163c46372876b102220da787c65f1e1b15c43794f0b8dc2113c2a844db89a6136c06e4f098d5e18d42a086d09e0f1abc35c86ce89e713c427980329e0b195c168868484ab089412a4f038caa11b2780c2d10cae0a2a365c6af0d953bfe26384cb1675) (ReplayFast.packedGroup 6 0x1bca898c35f05da0d02897c579016606da830c39b20c21702896c6f70de504fe2b78510827304fc00c8138a25718fc7a651298a22449e35385e2a24b13bc28851238d6220d2890c0fb09c5447e1d683fea23b1d1c0c6511b8cba1bca88cc6b310691ece3d98470a22f20d43848684a22b03ec05c511380aa11fc1d383e0a2230b9c3bc82f6a21f1f3441b510d8ad213bc289510b89de145a884c1770369441e1ec85168c93194c41787f10c9144163638322a2070f4c880c4ed0a2943fe1e98518a1fb20d43fd864aa1f71a9c2f285e300b60ea41f050f989da144a87bc3d90bd143d61018394a1e715b487947b38fe21eca879c1770abd3dd61e98f74a1e3172c01950ef8f9a209c3e847d58faa43b63e48504a1d715ac81c50e99042141434787d0a1cf07cc2d350e58992195423750e38266145a850c5cb214143860bb90df89ea157a86ec34d0de5436e10081fb01b94366168828ca1af04bc0c650d58ff620d2869c6e50d161f42868cfe30d95433e3dc87d6a19b20843ff50cb9fc61f42864c089010e07c40c550c789d61542862c0650f3e3f0c7d2879b00160912861c08d094a1ea27ffc08f1ffd430600c823ca17f1bbc378848aa17b15ac2b150bb80aa02da85cc45d08c20e9c10850b78e2e1e6285ac3eb203f407c03a50b383aa0414810435b856a0da41ad50b18ae606da74cc40908263a62857c5670ae205ec00c80b6a15b012405b50ab896619b2854c119035d429e2c884f50ab916fe32f84928b7316fc37485b8a14b03fc79ac04f1e69428e0eb814ca1431724019509f89ea159c2c3855ca13b039c020846b013d426e0e8837d041d184608382e08c17182c30886aca1330a7437950978aee1bca84ac7a107d13e9e7d38244a1270ddc841509187560f82847c38f070e1bca846c4af07fd422e09d8577036542262768510a10f040c1be82dca10b13ac2a6501582064052841c10705c9420621783fea0ff12743d4507d80d6077406e507b8b5e083a83cc81b20ef00b409a507587061bca80ac1d1202941ce0ef814ca0e33e8c00c8f40a0cb0d941a790649ecf01ac7b3506f86fa2a12836c54902d941ae2ba86f2a0d31c3c11bc74d046d05a60e28168a0cf0d94832c2ed068d418e1b080dca0c307848114f4b83c23d2a82fc4ed079941762cf84cca0b70e7c1f45059897e19c27fbc0ef030a00f47fb505788d6027279fc1011e7d415621e807e9fef0a147fb505385ee1dc43c2836a854703dc10342a185460a8437950518baa1ab2827c6030ce141363d487290e1a1e8403a904b800e0fa2824c245208f1d6c3d083eca08b3dbc11e504382fa04f2812c17d0269403e011823c9b2f3e9c3b74ceb99d605446cb4d4f8e2201d2675cceb02b2353a805c3a507fd208e0268f4085a70b4c411500986f20cb2154c1dd1f510a9615486ef054940163de84cc9ff703ec24280b89fef026c38d827687570eac1d486ac9f97071c3d44fc180963d027dfc7bb106d05163ab872d02893eee3638328864f1b1c190431f863e1a941934fb79f820faa7b2c10f02891d963b2877f06b51d4604387509033019440c4f5d80ca3eda3acc0e30eb1181e03786069ea702347fd46fd80ce1bf2781c0ed201d16162558584907b0afc805483b80ce3f2a41cc6211eb920ce2bb8f64906301bc812482d89364012415c0872011208e15c8fbe9037015c11e481188463d4a03ac06100e9192636f86488c971b7c32546478dbe191a322c6df0c891536370854c82d302240b4424380ca090a04fc087013d09de045827682d702240b5416d811205b21f6c06707d90fae03383ea8137021c04d4453811a114a1f4c06707d10fc603383f087df019c1f7424980ca0922122c0650489091e0328246828b018c0a24451811a114204ec0870139028604380a0900f132478142fb8d660bea17cc6b305f10bf635982fc8a0f1ac4283450b8d62142a284c6b10a111416358850485ef1acc17b427b811609ea366c6af0d99154637085508a9f1b842a746d18d5e1b42281c6b10a0509e60458278900301ac7dd47f590461fd23d2c8230f491d76411875c8e63208c39847ef906620c23dac8330f691da641987688e8320cc3a040139036004a3d4c82b1fed1e3e41587a88f1b1e3c3c647798f1e1de23b6c78f0ed91d1e3c787468fdb1fbc3f647d98fde1f623e6c7ef0f991eee3f787ba8e8b1fbc3a247fb902220023fbc8110fed1ee640887b88f4f20443d347f1907a1fea3f3c83d0fe11e0e3c187e68f8b1e0c3e247958f061e523f1c8070fc51d2e403874a8dff20b437f4791905a1e423a6c82d0e991b9641d86e4906f20e4372483190621b9241ac8370dc91c0641a86e480271c0400946ff8dfe004a3b7c0650edd410635f86da9eff024c7bf503f80ae3d8a79dc1051e75116604a8458817b023c05e40b9811e02e2126c06d0499116e04a845a88bf025422f425180da0942127c06d049d094e036825284ff024c13f43ff80de0ffa0a6c06b029902060348080816f023c05b40b5811e02d205dc08f017501f6034807c82f702440bd4f37809a3cda7dec1011f7909560368254a07b07447d4c06b1f5140ee3ba876b90221daa81cc65b0de506be03581d1029906b60d786f1035940de32f82a69f3301ac0e88f989e1f1be41a88f0ea06b197c2455033804200bc1ff4d9782be)) (q (ReplayFast.packedGroup 6 0x1b42728e6f1dba177c719825910d149fe928927f0a82242293fc4cb080249fa940c5410a6a236c3619256a4ff0364066806f25011876265840101b20334037861d24fe109c940c4e51dc949fe20080d9019a01bc2728ee88c3b104c20a84cb0802036406684e51de9186630e86a10c313dde7bb86d0a4fb102475841a9835202d293dc5db0de542662449098a20f13b42ba9106a4f3197c0598494a4ef1c141f8527587461142939c0d700423c640bd5271903e1dc417b4bed97462edc5d0818117692e8e5d18ba503062fb25d1c18502fe2e8a85acead187d228e26588a29be3004400290b49b2b36540aa8df09d5b103c20d8eaca4df1c343cb83e8a16f42dc04e526d8d820cac8eb526b825a142a829c2e720a549a616a8370a4cf01bc0368069183e381e70382631c894996037806d00d2102c2118c1e91630b54458526384ae096461b48bda4ae22f2929c0d901ae01bc0359252a4c335b460881551b7d497e12e815f1a1949765ee8153177d496e35f92569b8b01b40358069184a35cc0aa8dc4a4b301b4035806924b22f640af8cdea4b301b4034815902a62eea92bc06f00d64956276852e917b495429e85391179495646b85431175494e29784f50b293a8e8418ea2a4a3452c06c80d700de01ac2ca86bf09ea14ba925d24b00d601a4927cc4302ae2f7a926c14f17bd492e0348bf699fb33f40aa815b19c933f667e81511ac105160a28248a4932f9c0a78bcaa48f008400a813aa48b035c0669243841e0d4c1044c3984ae30e2897c355225d49063b882f8a47f22f40f988b099db05540ad8ceca47b1bcc2bb857907c148ee5f9825f17e948e606682e4a46f09841348dc0a46b0d2c1cb52338ada1bca918c25d04b23872450c86111420904460522f8cba17aa916c06f00da48ae2e3861aa4530974746522781b20334272435b837e0d6a37ec6fd0489489635386ab045d488e1768733869a0d0a0b5c0e7038e060c2a590570e6605aa910c39f080a0fa290fc2c10489487609d8135243715dc2884d4f899a353c3e042d780920b5a90cc01d004a00ac01884f30a29485e7a883fea42b12f41ff4dc79baa09746e3521381b60344107521181a219c2907c3a708b105ae086818302d548367ca824c9e330d3c78c520b8a9605b28a1c2b122853d960e18f64a41313dc1d986aca14f0ae412447218ad6115485342d781ea01f2169c08d0c86086416b82d310310b5e16782770ec60b5c390520787be015c2f452058b6e452c26d513189720ecc22d45bda1b616f23ebc7fb0fad22361a5913090972234423812d10952236095812911191cfe036824f005203720c5c73f0315480e1a586f2a4031adc36551ff8cb211b28fec4ed23f71b1c3564f558df23d528fcc04b00fd46663478691233116f62b985bca3ef1a4436651f583a640628f9c6ef0dda47c60d981b100a202e28e8c5c723a147be32c8099106a1ee423951ed8d8e14a28f5cfbf100d47a633185c50c89479e1aa865f01660aaa8f2c3c507ae00ca8f1c055017947861208e58a3bf23dc313886aa3bb1bdc7a651db8c6221c28ecc5c707f2186a8eac2310d6647528ebc6f70db147563808f8305ed474e34a85049f4f3e9c03a51d18c76178a8e7c6bb0b8a205a8e6c4c70cf9472e04a80910ada15828e4c0290499471e89f85a2a33b443c8ce51c58dee41028e1c4d50b8147060478027002e02448dfc13b036946f62bc8490a3770ed42f351b985f21de441487d0a1d3049487451b7811e024c32e82aaa36b0b9c09482f8a3670b9c17c51a386a6023c04891a2a35b08cc17391ad05ed46c62b790f8a35f33e40c08c6ea23b447437251ad8ef220a48d251ab8d72469e35791a6a35320848d251a79fc6469631886cca34715cc10181b2a1d31abc29b88370e021f3487451a1889e19128cfc12d05f21f3c8cec539233713ac2825197812a02442b49196a333141417c87cf8ef21f3a845c08f004e005c048908b0359465e2778562a32b005c014823ca3270b9415245fd8bfa1ab28c8c8350e1219f2407c80f1069463e155918d81960b928c5c5c70d59462686a8646a2eb1de48ba5187904e3c1a8c2c4e50921460e04a80910f01460601380d3029945fe3858504a2fb032c170517b8e1220d2876d0ed0e0145e68878502a2ef1bc41cd517590521b328b9c225049d45c602a80b8845708ac11686aca2df1ab41168346a2db0874127516b820e138a840c3a5210145a625283a30bee0fc28b3c5f707dd459622d84610ad6437a8b1c08d09461ea28b0c2691cb1457e2cc85829bd7457c2cc859f1bd5457e770859d1bd1457608181d301b9456e08181d501b94566275854ea2af0fcc019514b80d6452a8aac46708ca31ea8a9c6af22a33f8c7834d7785a23c72698d0cd0c8d33c633f8ceb8e122092670cceb19c205440af8d9f0c8635da670cd3102b233843218cf09a6334c43218d5aa29f320c0ac8c68a29b1afc19686daa29701bc295501f820a03dc64043098936103c80f83ee86070c0c3488308a29300dc233809ca28f152c2285143850a450a8a2c0570275450e04d871b04e945062528643057a039c233809d0e2a1d843c78453002209ea89fc7ed106d44f602d8032a277173436286aca2730344127801b00f9447e25a911ea26f0d5c1398340a26b0cec83251339f061e1a1cac3950346) (ReplayFast.packedGroup 6 0x333e101884a834b06943794c5b84b2388262bc015201d2f965f2805e81c70614071809c97cb01bc0348c5500d201bc035815317c92fee2d8914a91b715dc87c48d791ae150446d416b804a00542b78c5a808b01140b54bf98d4e145a47ac4ed0a2d217e361853290a70a2404f48418b8e178a1c5c38b20e91c2e38586d0907f01bc03586a70d4214ca3acc77905f9187635285328b5b1c2c281405f80be12062be914a884f1b347c782f887cf104c20784151de9017e20087590c3a20fc2d68427081e1024209848100be0f9c7618f330b810f9e200840f0812104c24085ad019a008400a884117f21bcc1f3928505c5210606c80cd1d66420c62b84e08903492c77085a91db9017e41f84270eb218742d6848100be49942e0405f8eb2187441f84270902104c204806b24ca017c6f481551b1906a610c881880bf1d6430e883f084e104c2409265082a01ac02f8dfd02aa367202fc7590c3a20fc2138413090201b4035805f1afe35cc2ef825d1ada0f9c0d48c910512214a1f3c021002a4a4a02fc759107e109c209926500be05546e9405f8eb220fc213841324ca371441f842710820f9c242828100bd0f9e41f825d0eb20f9c5fd885e9083100442043e784ba214a02fc41308c6017c0aa8ca280bf0acc12e80eb0826017c01b809f0e321d540aa85df1b7e08541f38143048512062d684810826102420080d9019a01b4035805f00461bcc5fc8ee11b1a398474c85af1a9603ac1598de909c23b6c0de84630cbe121c250827f199e23d4742448188261054204840f1dea49ec76e44278eb2187441f85ad00de01ac2138481084605646c7448180de218c2008ee508364a2476b44278eb2187441f848100de01ac2d784271b2205546f74cd385723ed2420c0d9019a1382213c83f084e18743ac84810b5e01bc03588411b292fe606c80cd1dd9210641f841d0c3a1d6424085af00de21045fc8de498af0e0c79e82e097f301bc03581551b1523d601b8ee89083033420080d909c218743ac883f090216a42d685df09061bcc4208bfb11ea2fe41aa885310bf0b4442f4bf98eb2008400a813491eb0b1412e926690831bcc0108015250a01bc035923902b235ea240c5ad08020364066806f1dd610742118ed91dce12042dd92651e3d16b603786f9108223d45fc85ad21063a7a5fcc06f24723a6c2118e9c91eb1be4207841311ea16b491c8ea091eb3a8c779484188020364066806d00d6017c0758841081e102420a841311ea09745fc8ee11de6366c77d85df0b6a138471a8dfb08c6121401c81bd07ce334a5fcc06b0b6216b46fa81551b3123d673885ad1cdd210647a806f02b2055442048f580de01ac6c88d93084616b46c748419dd616c46f7483f8c3a1d64200806f00d22fe441c883f18aa23d46298c57082e312c2ef8c0d25121be491c8c3104ae21b241fc06f00d220e48a58401251e317463184030936313c92585df18224a1c0368069184a08540358be901ae017c37c85b124722ffc61b81bd01e20acc12b883f18920d9417f82430eaa21043cd483f856606f402f830106d2090c41f8fa0a51f01bc034883922961004035840b080a2f9c62f8c4d251216c40ab8bfca513492c943c5c124f649960108015034204d2925c025002a143c62dc57107c12fe630e914b0b5e492c20080d9019a138430e875922964a1c5fc43e78566085414483e68353033400a81a887cf1d4404f83e70e321d541224bf9a51e118c2d785ad0b521004066806f00d601a402f802317f231545f48bff1822313c0de804725221bcc6a5865f090e316c170827f1762128461b928901c649943a8529180d230440368c25004200549488c3704ae2fec42f82d110a64a4e1aa813497f7008400a928497f316bc037806b00d22fe45f2815717f54a461c1908297f301ac034840517c6055c5fc528f80420054011865b10363cb41aa813d251b13b409f528ba4b60cd2944c06d00d20acc1588c16a50f1d64241861d2296008400a8f2d069e0f6409e5273a2ea46ca932c2850512301a240c025002a120428783e09e3f1bcc776c48309c13ba614287509ab305dc17683429a970364066847909c1344601280150cb60f825e8c57521112ed634882f88c3b187447648f580de01b473492651ccd218e4318423084a3bb2431cee5084e3ba23acc75900d201bc5e3806b19d205646a547598eb210542098d590eb2187420088f5244e10242078d4710c6177c688486380da349412c886291eb1d64209840f1aae354c03585af19de0554680475980d22f045e788f524a21afc37a8bcd0dae102c202928717961d645e248f580d22f3c30e806917824a242058411080a2f2c5e88bc5250e1d642a388ea8eb301a4200805f004a00542c391b111ea16b478f85df0bb60f845db8bc91772118c2429273011a12845d0875917694a260348bcca50f01a40368bbb019a0afc1598bc31fde2efa47ac5af179a102c5e5461d8b2e1874265840101b20334037806911ea1394629528586a604d2941c73102c923d630e840101b2033427288f4a503171c2f24759807e1d62630c6a70d4214ba61ccc39184d23d6265925101b201b40348c2318ba150494088f50bee19c4630527f8c82171c2f44f778ab21652719c0890eb1187630e8621099649fc2098f7724fe104c204861d0996100492880d9019a))) (q (q (ReplayFast.packedGroup 6 0xa9a965c4ad0b6d429e8cc92ca8c3b47b430e852906ca429a98bc69d0a114c5636f8a7f14be19448a852938e8e4a4c0b390dea62713f40bc855ea6231ddc3bc87cd0dca1a542844edf9dbe1422987c6b321954ad632892b4a61b443c285513b85da44ea985c3ad096a116a944c441009e1122833c17b20cd187694481d903ba18741a3528986820d143529288a6130d040ec817aa4e30b9c93853078b8e4c1636186aca6070ec40908f5108c14c062ba8475095a144427884ef08c13eb67d6852aa5ff12b427252fd812a13cc2888513074e04c40194f1b9e36297a97dc461095a125297cc0db06c9438e2ba83db21c54bde1a8912ca5eb017c46448c580be2312461c05f11854bce93f85eaa5e300bc00e813aa403480454d52ef8a6e1b428d4d1a90ffd4bb61ab8304a5d7132c319867ca5d304b417382faa5cf0f3c93344d789ae0372972c12d05f14b7601292dca5c71bd437952e18d4e185296fc4f700654b7606c8460a5b70ecc23052d98d8614a234cc6c30c3d1a2634c86870d12192c3eb85508d3320bc87e8f8b0d3108b6116821f0bc94b5e3119200a5ab1a9c3508528a5a718bc36552d1879e4742967c1d7023205ea966c53721954b2e3e892c9903e44763b887c722394b1e34e8504a58b041427252c3825a1412960c81f0da14afe3f78701103e3e0c5da86cca57318e42e392b8908318e442052bda21e142295dc6bf0a514ae635e8614a56f3e0c17e4e939d1e372c2ce8e928a670ec401786bf0a664824176814ca56b171487e52b380660bd4408c4f90d590f9e1f38810a5631a9c0a48122a55f052427c81228d9f04ac36752ad85b60aba955c2e7239d4aa63318b56a54f087c2f452a589962c82951c3cf0bd10f4626b83d109294a861ee929f847617a294ecf8305f14a6e35786b1150d4a661ee8494a1fb1b7c87e4b1f8a6a14dc58f52978d86190245dc05f11754a562658684a52707c40c45291822604f26abcd011aa616746ab511d8a0a3b7e34e82f89bd71ac4097911c9aab3f8c3684d039aaa16642cf8deb0a02340a6aacd551dbe166c6f3528f9e0e297a944c1d70a654a1e29a853714e14a1636f8a9e9aab14046aa859b19fd353e0768d4ea2cb12e48b24be5894e2f9291bc0fd0101450e07291429b8f48dc6e351e18c5647828afc49d22bd0c260768308a4f70aec1ae4ff785623fda7d0c6a91f41426e081909a90a700fc429520b838e482a8b3c4a922cd415e0739056a15f15cc8575279857609d22c2c1cd0b0920ee15e883aa01f15a48074451893211426fdc1db1bf5038e01e80e2a4cf15e493c51e98c9e47a2932c1e106c943862b690e0a1470464851507181fe41c2418c0ff106120ae070882a9e371abc78d524b8dea4102619cc330172491600d827ea47b17dc37e46998d321542913c177243f157c89fc6ab068d30ce068827f0062116a607cc33181e09747114c3384ae0964619428d851a227286ac33d072d42b637088e2851b0a3448150a78d4a0d0281cc8210d99403e0bb8e9c851b1934807828d207141d67c58550a073197444346498d664352146c6df0d6602340458649011a021c0458f11051a19e441a87b908dd403e32d88d29f6b0bb41904fada3da40f27d0c34306920d347bf4f8f843a09427bbc00d07d13cf6354861a9e3f1a1467586d09de70e7c1f64eed81f602ea6f8c4b90ce51bf66f886fc9dd707842ca4ee98432429a773cec11da2190c7404ee18cae28d276dccfd18853b6667e8bdf19fa055c5fb4ea3963a198c59048398d8a171c30a43e787ce20e2431c34705223db2408c3e718be204463143e787ce218a74fc0f521593a76277855e9d371ab41d58e998b9e00ca228c3a108ca1142742c36506960d1a738c6032429381e112827e98b7381c12e8c5a9c6b011c20c83ba9bf712dc7bb4def82323e8a6f4c01d074e48726f2c6c30c29367635086a71b373e541274d6580aa02d21dcc41708d60104073849b073e48843cc8fc30f221f041dc853909992f9e044810f03863eb25f2c08900ce071c382922091af0e7c24d909d0e32205e7e183e889030b9c40b416b8bee487a02fc06b0802017c5f2816b11ae104c2078d99244e01ac0b58be500be235c209840f1b3212046cd85af17c7056c6b248d780d601a40928be9081610145f38be311ae452c035806917d216bc5eac15d17a91d3e3a787189b2b13ac2814d938fd2169a6c8c5792071363e3a982429a970e2c19a4d11a27e169a2acc55902f523ae11e85e882d705ac0a8805e91af100406c80d700de01ac01280150a56235c1f0910d0b2905ae02f815302d5235e883925111ae14d429d88ea97f70dc42d388a38fda1e2a0b5c06917ca017c20080d7019a053c5ff816b189e100c62e88a31a96083a451c125244e16cc28c8cce82d701a402f814f17fe01b46128d91024a100406b80cd004a00546c78c5d02d608241079245071a0de46248301247a1004036806b0dda344428988a30d461aac194416b8802017c0928d9100d2053c5ff816b17f60e341c28d930de52fee200816b00d2017c092814f17fe035c0668207069e2fec6c9d0f91a212fee5fd86f29b23017c0348d9102a2054c6214d9197ca01ac0348bdf0826360a6c7cd4b244d2f9602f8be502a201bc035815f1b2123d62bb88f49b1b19643f74d8b85a20dc26a5c5af2295) (ReplayFast.packedGroup 6 0x417c79548d191a22356327937091a34cec9c38b8111a223945b488e125f9234635986e107a60f641da88350f722404482938d07b2235446892fc920b2d1c5268b23089e13148ff4901920a240497e8b78a70f4e1c5c083d30a8a1b7c359870110424e2c9c48b10a7171acc36f870110420f4c2a283d9076a4e2c9c6c44f23d54e2e58293898c5e1b429c3c6b305c61c044108b8107a61514590862916ea1edc9b787d0a37f150c8df53858c9e195c51e537b8c9e4dea9c1d3830ca2194c5175383949219645a1537f8c721b72516c64f14594dce32b8a10a6cb07fc1cb535d8d8e3ed299dc6b316e229145b086df0ca62e041da83d907a62cf458c9333906a113c3dc84c723fd4c4e11982f6a5fb0f7c1e983cb0aee13b49b990f902624b8435f803305e61ab2970c5cb0b8e485a968c5e3266617aa871c4b30cd623ac2724b8785ea1ab25c0c57721111ede2e3935a85f70d3c04a82fb096e37ec2ca847d83c23e1a0c9c2fb21c228e40c9865305f61b7c359844d1ec21edc41a87fb23d211f45ab47b783260bec7b086530dbe1acc2268b4b16b620d441787fb1f1647a45ab85c70d861edc56386b920024b823dbc44d05da1ab490484e90f6e154442f816726461bea475c65b25a1217e32d8f1885f7403c7b0937310be403c96e8577069e29348718b81142a0b9c35c88eb0cb60f645c385e90bc608c431086cd103e1dc417d8125220d438e37d86f30cb6117c1d883a70a21217e0c992fd0ca61b7c35988350dca1fec3bc900f1ec215dc22691e921c6117422f80db005e0ec41d38517024a05348d9885f15a9438e1a7865b07b22e1c2f4823126522b5427686c321c6478a986c27326b94bf68078f6126e62e042bb834f0df61bcc32d845f07664d6a8f1c22304792e064468b812676117a5c3c6a726c92e061ec865b254e2232475c45f0062007497e447da0024ae2171c6e116cd064e1718193074e0ed4359844d08fa28b48f1845b095a2dc44bd8a4b168a13245c0447d85c6064c475847d079e11d41ee8b7126e22d641da86b326fe4c4c09e897b16424a940978535170e4c329bfcb2116ce14d4949534384664ca222ac6b9261d0b8e0c983a711d61edc32d845516e24dc432d8f19079e0ed45ac82e30dee2c7c5b392938dc24d0a171c3a708c212e40688f610cb63c641e786fb05c64ae457c8a4b08ea1acc1688b21254a2dd45c991d38c4a445a5c1c7ef0f0a0dc23dbd0e108bd064e0c988eb233a2dc45c1930b145a2d643db8b7909ea4aea3dbc6b3089a14dc525897b168a04bc264809908de1edc3dc87c923a620d25c1d371233a15ac32d8b71032623ac9bf8b5916f24c9c4bd812f0ad61acc57c81f1252604e41058b82a7030b44340519d832623ac9b88b710d662d644bd8b67025e1b848ce537f96b2187698f897a8a6718842f34193a1c223ac0c9861d08ba117c06d8f610a662de230ec34f0cb615e437993710c394dee32b8a488c3b187437b8b788c3b3d84359844d0df62d645b386e1105e3e2c863816726f64aea0c9c8eb16e2064c226861d26e3195c525461d8d662d645b385370dc220bc8658f8b26e1064e1a78f6103261bb42bc845f07624a9c30e419383260d3c3648f610df61bcc32d845f006209fc30e41938d922dc41a786ab07624dec230845f095a196c95384950de60d040c986fb06fe0dec5258e93059e27da9bed35903614dee35386ab07623db422f93798cb617a274dc03305e63a6a996c88d06be4cb2475c8eb201e1acc226937916e228b49bd83b507a6478c26e8b45149625ec9528b81a3d602645c0537b91d644962b49124a6f315a4277937787b214429bac3a708bd28b632a865714594dce27692baa6e31a3c9b7855102ce4c8a9b7c6b915ad4db615b82d891d72f4422f8031003a0ec41d983a71ee623aa9b2c57507b2145c32d92dd0d52172c1d9936308c2044c06d84ad26ca05ea94ed29d0d161a5c8dc4bd187b22f420c4c1ed031141d636f882f20ea2da29b5c2e715b14da636285cf0d594d9e703834087b70f6c24a53658aea02548718033074e12540cb8516a6c709fc1a3529d8d5e4a729b0c6af21954d7e26285a0a1a31abc868535d86ae0d129adc2ed23f94d6609291b2a6af291411989eea53b4c3c380869125394d5635b8b40a6a715a4277805b00ae145a9a8c6b322214d3e17686c10d594a9e953827ea69b1a9430d534b8ca61fba9a4c23305154d1e36f8b53165a2d5c58686510d6e150498752e18d861c0441086cd0c424b84294532b858a4caa953c5cb254d4cfe3bc933ea68b0edc29a934389d645e29a0cf83267f1a4417b533d825a429a99dc03104fd4ce636f86b116d229345b98b2309d6194c29a90eca66f03dc05a506782f6419c1a2533585da22341af86c10656381c19051f58fce2072878c5eb0bca0f7487851bf83e6344222ac34f0ad64c4c22a8177244e157c35386ab1eda0d0c2f4847f07ba09fc0d991bf004647d2999c6a91ed93f9e3c68fe6a5074a0c3c3533189ea47b2997c6c7231545e63589178a4e349c478351bf815246fa996ce071f694a4e94986e4a657078c1b8532985ce0bda913c56d069e489a3acc7590dc94c9e1a5912ca64b194c32889fea2234444372532386960bb41af8342a643026441b87bb08e14c7e29b812f214d4c7602980b6a6374c5c17d5319858a)) (q (ReplayFast.packedGroup 6 0xdec1e785e9208a02bc02b81b486f74e9c0548f7d069e4e942bc865b10be0bec1bd84f50e42158c2728485208a4b742f48381222606ca242c5790cb602bc94c437b8cb615e49d38eef01520d3c9d2885f05f62b4482285e90bca0ed41e486210c824b7436183810362049428384e906f64dec5b284850d624af2242cb0b150d0dee2bc865b069e02a49d28eef15a241142f483c90bca1904361850709d218841da86990cb60d3c05493a515a241142f4857910be4e9c1e492dd070206cc24285e506f61902283cb8711210dee42f8ad125ba0dfc1c0837b06c21b0c32d85791dde0d3c9d282fb11764e4c9c892fd068e381c30f8b5313ba28e41678e9281534e9c32d817715a202a418385e3045a22341e783b505f6141c5508f1b107e2a22283c65b274e05dc56883070152178c116888d0bca3e7468183cf076a0bec5af937b16ca2d6c2838b6909d645e429a8b2296bf196c9d3817715a20c1c05485e3045a22342f2834f0e163e74681885f06f60f3c1da8b5f0d66222c70985370fa2207c3e38d950a064e1434a90ca9c27384c318862313d1384e34c84eb16c12d7e17d8b5f1a071b0c30d861707fa19ba5afcac713ba47845ab4ad18af2196c00e80af07ba4bea41fd28f103e1f1c6ca8a928a0f2d943598ad116d62d7c9558b6e815302a40488307107e0f241e783b50c4205cc17d86410d86224427485071e362a2428187cd104e1b44550450782ee0c1c04883c90d8605cc44884e9079e0ed417d850726f62d94585917916a314e429e8b1696171acc4ed8b51161628dc26582cf222d141e183809107921b0c0b98891079e0bec28385ad8b5a2702653c541161927062a28b528a0f13a41da8507069e1aac1a082730da2207c3b488d513ba28e41679348920b193c770461f8d86165428d84bf0c3d20fe32d834f0bd21c2e7f5823d05e60d020c9cad10a6a2ac2054c0a9079e0f241da93a706be0c1c0b9809105f61904361889109d2064c78d8a890a061f34413928f1541064e05483c9274e02441e786410d860c1c0b9889110be0e041bd835f0c42064c35984e9076a05cc0b781770af20d3c34c937b16ca1c2c41f81b7024a4af241fc19705ae053476c470ba6f645e234cc5070b5b14dc29d8b188a0f16b436844c18e16141a0c9c0a910be4e9c1bf838106f60d7c19e835703260f2404883cf0c821b0c18381731122177c310816f0af2196c17d817d11764e4c1099225047e1814304869909821244790883f273624142a08ca6920b27041198a20898322ec048819705ae130428e8ed88d330f3c45d865b02fa1a642428f21107e2414653c9db046628da482c6d1103a1dec563830585ce1ae4182483f9c3a384c6538c0b006e450a34cc0910af212440cb82d70982147476d41939bf6064a054c0a9060f05cc0b781770122172c2e48f51107e4e4a054d3a706be05bc0bb80910af2196c2f48231047a3e74011803125f602a40cb80dd21c60c1c1fe8698860f188432083f5099e196c2bc848b1bf6217c9d3838105f641d42958141060e2a246818a98860f37ec226835f06ae05dc0b3919d0326340c3278b7311161b3440f881d0fa61ff43bd90c7120a0c1c5645075889a05dc0b382fb20ea2a245509201103e2a4c3e990c6a0eb37ec22693a706be05dc0b386b3233a064c974937b16d213ac83a52e98da2207c3b887d3218e4ba456550e38cb6438c800848aa74f1bec42f4f29a07a3ca29d2c6a90b964d8a9cdc9d5046628ca96ec34f06860d14179827ea50f04ec9cd51858d6e2a6a807c2cd06d52d7e5af84eb16a13c6e78d8a71152e14d45434f1b9e364a1c2a08a669e3729ac29d8a809df72afc29d8aac88fb034c23e4eef811e025406580d5230913060549113090a130406e4e9b8122007c9cc49018d3a46e2116c22d04fd225677a8dfd0b3a3bea449d3910681224697e8e9b1ea201b4037866f0c3d223e048802926c5175e06685d691171ae435b8ad48baf036496e84e509150bee5c083d907a6175c26e83cb1202117c1ef82fb09da496c35f92fd2726224444a888b1112223c9d18543089e3bba448c89311224e4a480c57709de403c0bb8563096e24022ebc2fb17020f7c1e583d9154213b42eb8f1b05da4c8c1af888d0d8e024470392fd065201ac9c945d785f62e041ec8aa10aee0d3c37d86f30bae4d6c78d53a38992132c53253a18d5e1fba8dfc4c9237d4e7e2e286630c8d2a3e37086df151d3c6e54c86af145a4a147f18f1aa73b132433e53158d5e4c5294bd2970d5920fe2ca883ea7370d3c9c3834303a606c26aac6af1aa929ee32c8a7aa7330d0c1a2809327214e5e0488093068947fe3dd91fea72b032c069820f21154e4e1a79391006605cc9b14f2b9e562d7a9c8c2f305ea00ca9c7c5cb045d4e361a78f86a717083c0d94f4f8d663d3a9c4c6df1aed4e1e0d881b501ee083a5b2c6e10dbe2d92869c82921a54dc634b8691261d4bee97d8492a677124c07d84e4a6671b7c5648ab71f7f20bc7c58f0a920b1a6c17386450cc62b3217dc57705f613bc80781770ac612dc288890187b223461d3845a85f70bec4688901145a4ccc359933b270e2e045b48b79076a0f4c3708fbf12094cce2bb908907be0f2c27685770d7e4944289813125fa00cc7a880d30b294bf617985cb0d593cae3598b3b14864ccc58b49019ef2) (ReplayFast.packedGroup 6 0x188424885e5012e08c4147446f8cd63a9a054c2f3154211bc17d834f0a0a05dc05482f3253615b4870857d250a28b45448a91250a2a2429b91c688df2a64179c0a90a0a43842be82f316e63b643598a2d069e05dc2b688370f762d1c26485a503c606cc27a80970ac6113423742f38a0a14cc870857d01520bcc1a7817726461acc516856d05f623c429b8a690dbe471c548c1e321d206c2534c53702ee4c8c9b78ad705ce04b48dc48f18d662cb45ac86df0e023e0c26485a5158e078c9be42f3869e14140bb80a9145a14cc9918a290d664e945b886df0fde1c0440f8f8315a623b447882e70d72115453486cd05ee14ec17982f50c4208c458c91e50bcd14ce35985331d262a42770c7ef0fd205dc2b6834f1a2216840f1857d0366487c61985609d2702a428290e11db20d3c2b686fb0de605dc23e857d27063a4c5a384c90b4a078c8f980cb06ca3e1a76cc6df16f13a4e1a7817705da4d8c27a86c725f92a462998b72951712dc22d4533869e14140bb93a50ada02a417d90e10afa2a2c5168a9106ae14cc51686b314722d649c48aea95230d3c0bb834501264e32545c34f02ee1acc44888f115ea2dc452286df05a23c741ab8f868a6714dc3599371214e434c09287791db606d40d8805503c6139c29946298dbe1fba282c629152618a42828aa08f9b171c5484505815218a417d8a99153e2a2429b850505da4c52282c2fb015218a494d8a0515122a3c41b87cd0fb2141252dcd3125a20bcc17a91e48c5302a43148a5b15162da25b7c3f908912a761738f4e95172d9454e8b7909d61acc9c188370fb20d3c749816715162d1c78b936b0afa2dbc56c4a8b96ca4e0c41b87d91d26059c176834704e62d1c275844f1e2e4ad42be8a8a94e329c48ac4b6fa39e2a2e5458b76953b0bec5ad4a5b8152296c5b08b6f1539329e37385ea96df14dc51686b305c62dbc34790ca96df28b429b86b305c61c044108f8322f20ed45b786910d6e2d8c2e3853296df0b8c9874a9d85f62d2a53ac53f2679296e0548a5b153a29d2299c6d10a660bda587c5c70bcd2a765168537152f13ac37086b3106e1f349614a9187f23792545d3a50c760fe4361861b0a52381c89f4a75912229d4370853f08aa2b4a53ac2ed0dc21acc44888370fb22dc4275834f167a113c7858167068e09cc87e868d0d3629a61a7936300361acc38088210d9a3d3c310812514d234c2538c59b06e1296e17d86990dc21acc52d8a39158e0b9c3808f8305ee08cc4ee4a5b94b628a417d8699069e2d642a286b30dc220dc3ec844f14e2059c5878f0a94e30bb4359834704e64c3c34690fc94b70bec5964a5583e60dc2514c2fb16a518a60548a29140a0bec78d862914ea295453e8a71150e2a4454e84eb089e2dba52aca2901520bec3148a75140a3c6c547929b1516296c8a88a5494b72814547929b152e296c8a88a4e94b713ac1db8b6f1b2a113c3e6918714b52cce2758b3316dd2a5e502915114a12a2e51480a905f618a45028f1b151e4a6c7f18f0714a529d678d8a7714d6295c54b8a8114ea2a2a514c629015228a25a4cb490a052e1e29a8b6f876e1314281846d16931ee43e54533846214ca587c68f261d29ee36f845494eb0edc35c8a7a94530bec5148a7516924e0c5b48b47164614d45874b49945a14dc1718455159614dc22a9293157a0edc5594a7585f628a44488a7494f743bc6ca4a7596922dca514cb530d322d6c65382e308aa2b1a34cc6990cb2194451a46999652194c514462985f61a6478d80a915da4a6c5028a8f05da20dc3f787cd0fb2207c282862915211416502834f09d62d44949850502ce0ed409293a51eda4d8c2f4801b14d31bb476d462994ea29a41db862922f22e1c5464a05a64a29ec5024b51a18e29fc599c44f153d2c3e1db929295db0bec544469981521a6417d8b5b16ca4e0c3598aed2646059c5a888370f9a1f647498b33161e2c7e1db926a95db0bec5ad8b6527061acc176834f106e1f345b78ed915da4d8c00d803107c24a9c3768b6909d63b6c092850526722c7a76dc1b1036a03dc05c4aed96ca20dc3ec81671d262ccc57691bf161d3b669c186b316ca20dc3ec82ed068e059c5b48e93a18e2d1c2278b7896df4e0c5b28b3b162e2dbc1db8f2a9c270d7c9ae4b5f89d63c2a5aec01b00620f8245dc6e10dbe2d7234cc0a905f61a643268b5f11752e1e274932e96bf0b8c35986e50ef22d7c3108b490a6e432c34786910d6e45e417b83b50462179c2e39355076e2c7245dc6b3117618bc586469981521a641da8b8705c61acc5168b490a6e432c34791789a634e947b685e496bf0b8c5168b5e970f0bec34c83b505c61acc0548b2d145a2d2c5868b5314722d6441b84c5089e47fa45dc2e3145a2c345a987ef0a824b0234cc0a90d320b8c3598a2d0dca2e1c3bc86210bd608c417b88bb0d224b325c3c2e316bf1fbc5a4881f25dd0b8e36f82e296932c645b0883f0a764a4a585d0d30ef20bdc34b8691219522ee4f786351631224644886510ca628aa448cb390cb2290234cc6b305f60dec51686e50fde1de440f86990b8e4d1c5ac483f967a0edc58c47218b9617249c946998bd2178c118862123ee0bda30fc34f274a196c2f185e507923dbc9c945079a621b321bdc6e10dbe2d22057c5e30bd6172c11e40a9869e02a49d285790cb6)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe61da927e8e1713dc35646818c620b3c78f4533815e0bec29986f710be2a2454c8a2d152629cc3408a7e8a6714cc31c80af05f61c2c54c472185a2203a385ca890baf0b7c3358a9f141229cc5318a9b0a6a0b443318ea68a6702bc54c80af05f62a24299865b0af23bbc2eb83b5015e2a4c385853511aa4a4a385c0af14e514ce29980af14fd14ce05782fb15322a4c5448463140a1a042998a6e8d0314d45994533889e13ac5c38a7285e7006c016813a815f0bcc057853323b917be37086df166114ce05480af0dee217c29986b305f60d3c310863f0c7213742f7856d225a176c3858a2d0e421b7c3f7880b09921a04954867c8e4328b4264872117322c841db8b588e431a0488b89d9059e28d2385c6b3145a2d1436f8b2d0d02132c58246818fde202c770867d0a6a3a8a31bc7ed102517be17d86f710be18fc31c8621145a1acc17187ef101617bc31b84c90d0a19f433189f3059e291a31bc6b305c61c043e487ef10162d64264867d1d4614d458f45ef968a2c14265867d0cc62d02116cedb03cf01540da40af81520bec1a7898d015e15b40bb90e1274a11f4928861f03ce26f435582f50ac612dc22d801d074e202476d41e782ee0d3c054856d05f64e941768ac9269d02be171898d0a661acc05482fb03ce02bc2f7870b145a1b943bc822d159628fc99483598466279a116c5c70d660b8c51686e50ef208b41ac844f23d60ed451491d086b32af4994823114521792116c6b30dca1de4116844f23d60ed42f3823126522acc1db8ac6845b1acc3728779157a2cb4582932909d614d411891bb22f102be0f382e3131a14cc35980a905f602bc51687ef105e202c3f8822d1efa0d643598a2d106e1f6437287790fde1e141a784eb0c6e2d045238af715aa2d7c1688167274a3c5a31bc6b3105e1fc434082e70c6d1a0641787f1239e18de7b78abc890347942f1422d85c628b417d882f0fe220dc3ec87ef101619ac1a78e9302ce08b41accb3516c628fc57784c90cc64e02116cf7d15ce2d7c5a08a310cc60b4416f85391d4d02be0f3898d0a660d3c32d80af152205bc1ac83cf0bc608b4354836506810d6617d8a910c9e024417186b30bae0ed41ac8b1116c628fc57784cb05a2474a1acc6b30fde202c1ac84eb252614d455992ab16390d665ab8aeb14723cac58640af95a2196c0f3898d0a66193c1ac83cf015d0d661a782ed111e175c1da8ad10cb60b8c35982fb09022d2c470872106b1120624085392525175e56885790cb6175c39085e289032d5c586862517290d6635987010f921b943bc85e50bc608c41da812d2635079e171898d0a661acc05486c905f60d3c24085ed0b8e17bc3858a2d0fde1b9441b878510161de43ec88f108022d6457c8a4b11fe2d145b38ad705a2132499486850d023c5c1b882331e3a18dc0b381f503ce0d643fc90c3218d23c651682e31fb91c2e05486bd245a171c1a7865b15a2187c2f2816f06ca1c2a2f7c0a90d7a48b42e382fb069e0bb49a7888f0bde3a4c0b988f094e30c441a045ef869e0bb4447922d0b8e196c56885e50bc60f249c9821d1a05120617d82e30d6629c454b8a2d0fde202c5ac8af914962d145ba8b6715ae0b4426486bb09d61a1434085ef09012a5e32d8ad11e362a46548861e94e30bec17186b3069e34c45168e930fde20dc0b387850fb22d6457c8a4b16ce0b445388a969a630d3c176865b15a234c478dcf1b079e0c1e18385e29e37235417187ef10162c845ba86251e353cae3128f2a9fbb2d645a28b21268a2d9a7c3c45b003a04ec76d4f7d965a2d2c5ab8f6f889e47a2573cae716be2bba4dec36506852636054863f131a18e431085330c9e1b7c35987ef101626f451389911ede291a4dec6df0d661fbc4058f2b137a2b8457b8f6f8cc64baa795c2d11e0a19fc2658ea2972b28e436f87ef10162d5c575866305a219fa4c6c0a905be18fc31085330d66263451684dd172a3caa564d36309fa2b225cad2a515f2292c1688b92931b02a416f863f0a661acc17d885f0daa2d645ca8f6f0cae2864512898d0a6a0b547484b9595f2292c59082d10a6a2e527b7c63f0c423cae3f7880b1e37292c9528f0515f13c1e1eb85e69593006c9434809a28a179a299c6b3015214cc37b933510be22445b88ad30dbe1b943bc82e726ae0bda3f3c5f90fce2022299c34f0a664e9435980a91592224457a8b3d16e2291436f87ef0dca1e14405877905a23c1c78b8e9315a53c5e173932906e20be411881e3024a179437681b09e0f188431f8f05098e2c62749c2ed145234c2564c5330d6602a45b886df0c9e1fbc4058af511da291430f82d10c4218e433f866316d92a4606b836525b9187e2bc865b069e4b441e783dd1dde187a299c0a905f605dc45d85330dee4cd442f889115222d4c0b38e9314d22b22749c6b3106e1f6437b84eb1e164ccc17391cf166e2d3e35f86390dad2a4645d8b4f159e29a617385a5825a3d3a299c1771176059c35982fb0a66224441b87d916e216945a94a298dce3d32478c8f10dce1b5a478c6390b8e21042f290fb23ca0fe410e861a8b4b2cf45af8b608a6705dc45d86b3015228a45b8864f0fde1b9441b880b0eda1f640bb8ad10af2196c0b3809115ea23b45228b6105a21c84863844d0a66198c3218b6d1e0218e47ee45338cae196c340867f0986) (ReplayFast.packedGroup 6 0x12dc1d3906327314df637a8f4ca6e31a9c2af856307662a2a9b5c4b708b14d9e35586a50a5928de51b8539148528ce2a2853f14654d5e27985108ecb13e4297421b84361d9413a512180b632fa23dc47b224144b637a86d6a16701c47be912c8f5f01ac9cc811900651d9e2fb85f31d711d863278655139d09e685984af0a5106960d381a484ef190c15b84a508ce09e41428007000a114c13b87670f5d09e623382850c860adc079809f0e2a1d8413c472380c21c8a9aacf9504a14d2630490809c6b119471a5347894e48829a2c49b24414086080806903c2408299cc4a107460fa21bac38106ea1bca99ac15b02aa338a74ec5691d3935b60aa8d6ca66703ac03a532587a619748e8531b8f260eea8f5c65523d54c560798370a61f0d3c1a152ef825e46ca484d3590a2923262a292c089cf139c02f88c901b2035c8a585950fa30f4c89244e791da24248a5857d0d6a01ac0348021002a151409d87d109ce2fa2484c6bf12114bae67586cca5d301b403592e58d521a8419252dd983617dc61f517fa2fe1b2a865c5c700de01b486552d18cba4a865fc85e8a4bf0f4c8e850a78166429a918c65f254143de32d90f690a7039442952018ace48027dfc56d1f7d37a632e9230891f0ec46f4439586a60e52246c25924bd0ef624786ed0919010e0218411073e14041de52cd8bee3edc0b552c785b6037209bc0591ee204da961c05907c14b0609491b89687193c32a8b42a56b34f462181511b054ab6446835f05220e5a955c0a725594a96027807e9c3302440478e18a537023c04a8492a533024404a8562a5270524630528f82924a2629791cf0a594a1e0a48324a33b461c8ce50458122023c06580d3208944163559104a0cb1a9430f4e9b869e024404980d320ca3a6a93dc0f50171494e2e483cb0bc549462f585e50b920f82926c15b029e2f7245fc5450a8e22fa8c1c56d2305184e30986aca1630d4c10190b095631b1430d41939562064a918c5cb04721792916c1170369487e0db81b3022645128c1d1831a8600ca739c03302e64e6226fc4df0b291c2e363870a9c6f38dc63182591ce52c962a28b24a403161c86f51ff932a15044cd4cfd99fa2fdc9268bc0a3f70f6424a51f7879613c428b48118d8620428e9c09101260d1a73ec6eb036d386606580d3271532fe04a91d2996f07841a14cad995a39f465f82871c4d32b66568283051232da656ccad050a38627dfc1751f7d47ce27a91faa3c31f942b044df819e137a8eec05b0bc5415e0209056815f1aa411080aea18300b486051d3874e00ca680c459096e14aa677c45f0b920e9c2f44be997c634045e6815519dd2f8e77d8be317d13bee0a7815117fd2ac677d854115611cee6218e9104ba39520b4d2532295043608681690e7649ea8e7c4bb07fd350e2b684fd02ea350c83aca8b0ac5350e2b690750abe116c0ba8f5082e305c42af4ab195522ab429b8ab0938b27144f684c513a131266248d42a38f1b148c386aca37f0e9490b50e9a1d2302c9188e0484d708cc13551bb83c214aa8d4c30f0a5d46763638810a30f0bbc8c34ffb80aa3fea8a1c0db07fd43a68a190e8a30f0bc4019518580be2182169c2c105a545be0f99158a187430c9c35159898a169a8a8c1750ac5450e1318257183544fe859852aa26f3114896ce9504ba3962889c6c709f20bc435650fd8aee13cc01981310a2536262d68d88a1f702cc8de50efa3da2b1636386ab0641064e0c98ac49b132c8c5ad853516e531266c48151189143a67219231185d438e02c813aa1c315cc97150d3822a045c35650cb8c721af430d4f7d9efa390c1308c2ea18707540d850a78af216fa83ac56d0ab9411610781ac9fcf1ab408d852e9e5713147954fdd814e06ca7dfc4fd0abd3e2e32a91169f0f46143664f7d84be09a460d4f6f8caa469a795c3b70a6a3b72407c2d5101d3c7629e8b1088f311e43794f1b8a5e41cc2944f1788924a247a0487980be21e2770c0cf06c93b6e00d813b21613a661fc84469d271b7c5ac47d58b0e43822a7c7d50a9d11f61a7816f08f913663d587be89a3136426880dc9a6315dc28947d78fae3c2a681c12515390dae89b836a89cf078c2734b998dbe3efa5cac6c30d5a2e1e2e68e9897070f1c28b4b5187f211023b4c7690f092cce4b484cc8f1f1e3c38a4b1fa6821c02576c76b04e60a2a573c2ed26ce3ed2564c2e725c92a5e17a9362952313246884a6f8a7204b43808f4f0f924b1a52dc1511afd291e8b793628b4b0b9c36f85a4947b07cc5c14a298dc21b7c51e498d83e62fea40ac8150d0923fe07e81b691e3171435d866309af09042fc44cf899e135a42fc7d70c8911b6227846c8c3f14b429784bb0b29175e263846c860f06c40d9805102750bee173919e815f178c02d823c815302a40578aec815302bc54c830702ee02bc05482fb10be1bdc928861f0c7218fc2eb42fb860e0bec87080a9069e05dc9d2856d0d7e13d42c886ad0ac60bd47c344df81b6137a470c53d14d5227e35b91a923d1226e082820f01b6138a299c2d5142d0c1e18380af1525141631f91dc860f14cc44d83cf15a2196c282834f0c7e0c1c968489b8a0a02bc17d8a890a6618fc51682e3015e0d3c358889f113620bc7c58b511e9a059c3738a5a911f07cc7f386e4902712dc22e45338a661412404c2cf0cfd)) (q (ReplayFast.packedGroup 6 0x304c132826704b630625f7c25f18092ebe07f8080975b04bc98b8f4e973319445cc4ba989da4c125bec4e308952dee327890d825e3d3a00fd1db003d231e32d88c691ef04a494e48e787a6449c09f48c78aea0f6494d485f8ade43fa00fc01f12191536227865110be153244bc0d501a6025404891e090ff13b47cb401f81a618840138f4d0dee501404986eb003e419c37b88718dd21bac70c486b811e024c37386eb0559213614382851a19007e310937d003d1c161a591d2803f477c00f83f9118e18cc43544158cae35da106c09908e5007e10680cb121a213444b801f05ca46da00fc871003e213406582dd04ce09a40308095011e021400b80930052024411e887f1c3a388c6d28e21194a38441278317062212841d1841501c217b46b58e1f07d6070c15d8704912f1bac44b48cda35e33ca45acc991b42060c67c48978c423d3200fc84d065a007a43fc0cb002e00a416e823d1089007e00f80d301aa032c8e4884d0c42032c17290b310e1213600f80d301aa032c310926d2392005c04980290122301c74286a523ae0ddc5be823d10e22116130826904ce380a13bcfc32671083644b88f7109a18848ef86c1225a1884a01926d01aa19b4014824f01a6032c0478027002e024c13b886526ae15e42ba820d047a04f45bd884510fd219632d8bac84ef00a412780d50196138c13b8865116a239c46682d5099230d213bc277175230a25d6ceef079e4a6a5d5c2ed23a509de0498bab012a399404785f30be209da5d5cbab0be617c471f4bab9d0e17d47204ba98bea316247bc89711ee21325d3c09301220bb47ad4ba38306326a47bc0cb0c420b9493691de912f2134310883901aa19ba426c621280e213447b917c908b023c0498091112e2e8c2fa8c2d181a21145e34ba3811e024c0488c17180a2eec422c2871746211247bc84d2806024c0488621174e30ac7ad837728021a948eb88f6974f4634426d40310992df604780930cba4d3244bcbaf0bea2ea2426cb7d112e0354069808f0126024431083651d0a19c4a00834b0d4a314447b8c2123ae0de4432908b04be21345d68bef03022fd25bec8970052188412680d30126024479e8e8496f7023c04988ab975622ac5d38283175922ae14282871811225e31094032572225c0498091068a3e843779408912f23f436f88ab012600a4048862111ee09445bd8349068a30ac44b86a90dde22142f28653046244425bdcb7d0bea2dea95cd403257223eca00c0d50ce600a4128940b28014ae606a866f2571502e2fa8c20a8133e7494054078196007c06980d5239219bc30c534d869a0aaa79ec6a51e793e86049809106923e849a6540581aa034c04a80910d7e44b436b86e923c1500e06580171e81308606a86710052094404a8c210126500c61485f111e5500e60b864318514f463d093d0980f024c0488c069857024c048834d0689301e1a5834497572eac60382891855500662c85f3183d31460498c2d012a314462c864311fa4ae447950f18cb643c29ffd11f211a12429fec65b0bc52fe62ba83d917f243da9fdc6df0ca21fba9fcc34d27f209f444953f9806605e49cc50d5869a4354155529f8cba0f7c94f53f7855a4fd607c80b6a7e7172c11c90f6a6030f649339301214d4fc636f864f26c14fbe175812705f14fb6392839aa7d705f485b51758d7245d499453e982ee4c8a9f3c2030b7542de073933908ce42da5a6c54516994f964b5812d126d4f6e362832889af1aec26b45078b8a198c311850684d73f84135537786aa425a8cec27d1eb539ae9ed90f89ccf1b843804e498cba1792722c0fd041138362ba9376996f46740194cb3897e456a61cc1db196d304e6598c39182532ce659825d04b238a2659ce0d04c6392213bce671cd6391413b8cb285d30ba417c41f78b3a07da9f1c5690de54f862b3857302f54d5e37686f1055549ee2bb93568093012493d53df80b23d7a9eed1b10ade4f6e02c8510a7b31ae48d242378512004400382370ea54f5e32d85eaa7ab15dc28b4c95830a05fc64a523d895248f2808c03b074211a480893d381c201d29e8c1bf01e21ca29e7d3cf1c623a5412b8e58a79f4f3c132825b1c854f3e70e825f1c091a2636f86889dc716dc08285ba9cdb1ac43f74e659dc639942f88e6c9dc717d42f98ee2a7974f2c63853cd803a01f29e5ccf5030233ea966cc7b18e231f42548215073e101496652eba5d61a123a7c03f05121d3c42951c9a39203729e4c25d1ae5493e32e8f549b07360c9274bdd97ba05840aa8d7e97bb4f2c5ee4d6da79205846b653cb82ae30da9e4cc1102ae2f5a6c1c16102aa360a18cc253049e0c647ca53c7844a181412753c58a9205ea9e1c05902694f068698134a77f0e8c25083eaa77b033c06d84e0a77712b446853358df215bc2e0524da66a49345df4cd1893e12a466853b99e4217023cac7950e394ede026823d0cba178a4a7c97103e6253a9dac0fd03a2083a9d9c6f50b814ec64a18919048225c27edc5c71fb54ebe112824ca75b03fc1725387a70e07440d853ab80963d7a9d4c04b02754e6e07e820ea72743141f5800d801a004440c538d89da14b29c5d38b15ea07b44aa538b83e607ac4bb5389a00e19c282ec40b20b94e169b885630abe179c9c0c3a715151686255849f0b414b2e2c492cb0ab9418e1a5855f0ac6) (ReplayFast.packedGroup 6 0x3344640849b107a31a40eb8c6b011206e48e48c7100ca074463680f103ba31e415f879b1f86036c20083ef87de459c2f68671191107a60f4859b191120f66418cd11902126c8e48c7102ae31b400781cf03a62e846358c7901da20f2668d1c918e244fc5d0923b190e411c63a8cd1227e2e840058c6d19063bcc0ab8c689de7411c63a913f17423bcc91d8c87239231c406781dd0e4a31e46378f41057e085400e8f2304893bce3ad87a1247a48ec643913f174247246388401086a10ec63e8c7b0bea3bca823d23b190e44fc5d0800b18da472463881b904be0acc077923d080210d421d8c7d18f617d41cf9393208e4782791c5ed0bea3c8c63e523da27e48845d0523ba27e2e8421f9221819e020260bc2610582305a23ac47509c1478606391c918e217d42538247190a077c0f08c69060231e2836d06d08c1477e07780eb23b731b40058ba086230c4463c51d78c12093a8e4d1c918d2033c89f8ba11e82006c708824ca3933a1c8ddd13f174146be1708c7497cb07748dd41e99906033c89f8ba1001631b47a08157003631a463b81e918e20c5c12641e9990644fc5d0800b18da055c63481d718d602240d680cf1e820134637804f03720afc10a8be5190e096c8d7881903d22c3c48d51af81b619a22cdc0cf03ae31ac0ef8c8503a231b40ee8c7905862f9464384ab02c22e842cd81b901023d040278c7b0b0631f421a82488b074d1c2c1918d8fc61e725f2c16117423cd463d8081086e10fc63e8c8101e22f9289fcc83229e05840e88c6ca27b177c63d504985220b827efc06f1e63007c06e4eef81da1c8a743c00b18da387e0ab8c828883040c7b3414589361f047e192208017051463e800f0016321c00f80690882320463b8f4300323f7c89f4411886a4f3479142498cea3202114c67718e9051600780fd0452093c1fc8080801f31c40058c8701fa387c63a800f18fa020421a80f38cf63202007c00b190e097c641844119023c8463d839f082217d4159902918de0854824400b801e31f47438c830016129c24d8c85190210fc79d400b81fa3cd463d8eef18e23cc491080f30f3e31a47d28f9905fe40a40058c6e801f10dc91b400b842a090c12b8e8680130724031830100121e6c3958755001e0922004c00900160512169c4a505a544e603e8ba0a26f453c5d041bd837a06fc899cc69063a31e287fce3f190142ce0a68c68a153072c0e381c118d231ac8548c6ca117320480f810118da41c65d081611905419e0268c6f04ae2ebc63a501b886e02027dbc4370c1244e41ff4fa7802e0254065801f18fe321c03e843f190210dc13b8c7c9f4301a407f80dc9f2f104c6414f7d81160aec3cd4f4b85660ae463a901b18e53cfe1d5913c9e7b19ec643427797ce03c40338499011a01a479e8c751e6209dc3cd81bf038206ec63c8c8518d6024433c8c891f9e3d2a79ed0a522aa03c424c8c8320ba09dc3e04f3185620acc15b8c7318e24f1c6444be7880631ec027840100fd0a961f585f5190d09d633c8c74844f089410e82a504ea0d44113898b86ee31da113c225044e0d0213ac225043a4eb41524229843a31bc13a801b00fa10dc114898a84eb08a4112823101a203f408080ff18ea0a9413a8437131710c42f34275844a31cc1418c83190231b42cf803107fe316430485b9190e09944c540f39dde31c415980fd00ce3cd46418c7b073e40a47a1808118de00d421f821504ae320424d80f3268a2f9c3cc879f18d61d8c7d28243060231e413a833d18e53bbe7778c890c0a093c00d8f429ddf39c463a80fd010210fc33c8c809dbb10fc0404e8798ea39c65428e65871231da720c0692026406463892cd107631ca71fc67b18e9388e07680749c3f31dc07e8f308883188407e83e30986387c22080809c3f013c7a14e198816320a708c31718ed0c461888c768353022c0d44e039f7a371e33b8c869b4b097c12b825d190e31bc5d086791f7a32026d0c0f305820974207923c9a9b11d49dd4c178be6353460b4d7798d2148c6424d619bde31da6a6c00300163e9a6a3c1dd029a0064641840b082610446408ba11e7e321a66dccdb18da06bc08c8c6b038e07146428c7906f24992679c6791911336e0dd90a318d520ee41d8c8719a3096c3928c6e90772ebc20090a518f610dc21f8c7d19a217dc1cf8fb7214a31ec07f808b058201942fb883b09520e7c17f8f9918da31dc8388c790102100421f83eb27a23202652c5f7073e12a41f84275842e0a0c13a45fd8c0217f264dc63b0cba49fa64cc42f1ce1322e80791332625313e6458c4f081e3b72645c4030812317262cc51b0a423e52628cddf17ee05646b04bdb82b2057c0b08cda977b2ef40a98bda946f28dc1438283191d28de64582851ad528ce5198a369403052c494c6c70a59248e5008929025a248a500c129025628020b8c56d02e130d68aa8d46985b30b46a68469190130b6235846518fd308600e83fe827b014409e4c198f7e1eac2294c178582098438f4c13a2e645b41564c0b981638c472c82591889302e609826104b6302a609ce0504ce306a4b3cdc31ae2055460d493392ce04b44994c099efa44da602cdc72476300249cc12d025624e24dac25b04c23052489c9b503e607b448949b5936a07ac48c4bef8b2a225c06e4845982630144228bef182630144228c08980b))) (q (q (ReplayFast.packedGroup 6 0x19ec6438679193232221f8c713223e1e0c6428523229d0cde209841d18fa31ec257908082db320c64383f102022e840b6833718e90fc66418c8702da31d476e8ba1066f44f42598009001604145d0833704ba31c4302873e866f320c8ef84b3066e1104639870d07e23fcc638444180162e84259844100ea00ec01c883c888310742098c7b18fa180c84043f19f6219a4669433780162e8408284b301263d9c8a742a5874a32620b6cc8719a22e846418c771e6644f20b5c4e10ae2139208ece6518d9042e0e0916281df041c7e840eb8bee3694006d0c5001a0fc2063d01918e5004e6348e87226d003e0098c691906031c005800e800b001403a40e984ba416c002c0050485031e5d08013229d02fe38f8723182e17b401d8c87210231ea009c0270042002407480dd002631b480f80ef1912110413a401381de3224063811918d606ec0758c7f004e008400480e901ba037c05f8c7100ca0224009810b005e40ac39c906c81d703bc64484a5004e008400480e901ba037c05f8c7100ca046463580890236004c08580eb18fa3da464281c70e6a482a075c0ef191202fc63885f701d503be074866e81d703ac0138021001203a406e80df02da31e405f8c71023231ac00984a101de06ec636800b203e386437e8ba081df02247ae939305fe351a075c0270042002407480dd02da31e405f8c7101d632246d28c7518ee0c4c1bb8ee081d7009c05f8c7101d21cf4643811d023617f433840e982d605b463c80bf18e2046408e859b099e320464484b1095a159415280ef174203ac0748e7118e903be635859b190212b463f84b1190a152c2578c89001631b40778c75066e334430c433798e2166c64084af18fa17dc4f042a59b4a31d48498c7682d705b463c816b18ee0c4c66d416b892e03440b68c79017e31c4032811918d60224009801920561c9c3cd87391f4a3f0c1528c890b0a12d42568c7d190217dc19b801102d6369463a898b05c90cde24b80d107d620b419b4585823231ac0448013092e02fc638806520561ce41528c890f363f0c068810b003231fc9058c85097612c463e8c810bee0e8c80183eb066f2e84200807c854b042c19b416d823231ac08582a50b0a1ce40b68337897e12e4642920b18fd05b62c28739054a133c08c8c6b06ae02fc638811d0236009c01687370bda182c2fe8c7d190e1cf419b81c50026042c01781a902da12842a4846118fd1cf6004825f04c231d47d08ba08e6f19c4152461388c2116c2b5855e8b0b0a94267811918d6071405f8c7100ca02240098021004e0024815849701ba161464286130936148c63e461382360a9408c8c6b038a022400980bf18e20194267902b004e0084004849701ba1614642875706ae00b46409023020231d45d0825d0ce217b466983368b0b127484544cf8042009c00480df0b360c4606e84b319010a9608c8c6b017e31c401080270012322415280df0b36037464084af096212b463e8c8518fe152c1884337818231ca188d169231a1612152cc89023231ac0e280bf18e201940448013054a031c815879b0fc63f0c1888c7d0bee32948b383f118f610040088819254a01cc5d04311823231ac0e2802f0042009c0048523190a320c2c2915f0a92152c6408c7f211a133c29842a58d86047408d918a818f046c08c84ab095232147b48c7c81831ccc13f40bf9c2240c2009c013005a093400980bf19120b0c18840bf804e0084009802f003200b49c884f9049e1834309401398e20b04644866f18e20b0464484b918fe12f463e83a3097e32140108d6119020ae463982b318ea0afc63c80c7018202fc085802f0032009c9c8833d066e31ac2a5920b0e6e1cf47e187b108a231ec4318c6f042a004c01c8ba1214a2f9c1524d618582322400484b31e953166641914f02c231dc636831320111e0e2008599093a166c3e28783099a118c29885490afe30660e581c7039a31a46358d6118f1149e62c8c8519061664644822518e600c400d913907fe4d24200843718f62e8460c8f6109ea3e54293914e9833127c2618c7f185a3fbc32183a1183144e664480d107ea44e42118ea2a27b0584636505b84ba4cca2c1c59d038231f424d85831905411e04a84b7098600247d084429ce339c46364fef8b36130c63f8c2d0932133271ac4bd00123e8400b801f1062321a70fc0ff1fdd334621f810701010fbe0808080801344fc5d0800908024882004cc8319a23204004849d190a077c63481d5001f055c6364009801e31b40048c7903ba07a670f8c6880133344640859b07de00246348c8303be07a46424009a39231c46688c810b360afc004483da27a31ba007d1c9001e46ea2cdc0ed01e2476a1f7c5ed07de31f46688c81239231c489f8ba1001631b441e84370862321c63d8c830be6167c644859b07de31f46688c81239231c403281b91c6a411c81587a90fc61ef426684630a6215242c9857f1909411e1f78c7d075a472463882bf18f207640f091649c6b334464091c918e201940dc8c7f185a0e8426687c10f7a1e4c3d48e3505720acc6378c7318ea3c8e10f829104fd20f61f78c7d01b6033c9e683fe8b3702346f88c7e87df4724638883d18d2077463c82bf0372075c635808919a232040e88c6d01e201942cd8ba1081e126c3cd8fc301b60fba2cdc59b24413bce201905a8b37) (ReplayFast.packedGroup 6 0x1e001870d0f2e089c63a801318e20acc0058ba1000a09747d8800f1902042424d83e90022090c17f81ae8007003c004814d00162e8463a801318e2097400280df019a032c00782ff0d8e000c642851d1906104c2fe807518de00ec11482231e7e31ea001c2b300162e8412e8005094e000c0e08c6d203e38640e580e9000e42543ad4003800a037c0058ba100c200340758c81081e000a009c00f001238440a64003a09a000c0e54005800a31e40058c5917410016009800504ea31f2009c01318e6024c0028c7d00de002406e811d000a31f405f8c81097a33ca009c0bf1902004c0028c7d023a03bc63882b300162e8412e91df00c2022c0d4879b0bda1c440628c7b074a031c90a8cf2818f002c5d0811d01de31c42008584818b00ec20d8e22817f001463e806f001212bc05f8f3102d902fe0028c7d095e01bc0058ba1023a03bc638825d001202fc80c8c73018a1eb43aa81430edd0316124800518fa12bc06385ed07fe0e740628c7f19120024037901918e6190c009901d08a5031e0628c7f1912001463e84af001201bc80c8c730c8603bc6388219023a0acc0058ba104ba334c3a9876304f502fe0028c7d095e004c037811d01de31c4159800b174209748ef8009017e06a406340bf823a03bc63882b323be031463f808d00162e840098c89000a31f4257825d017e0af464385ed066e320a15ecc890cee047213ac1c9039a35da124cc89000a31f408e84331b8d08a60078009029a0c3c63b40c5800a31f4257806f00162e8408e80ef18e2097400490191fbe31cc6438433223e17b41148cd318f63ec401d870d20b61074641401380162e848a7800518fa01bc0048523190a12742518c811f7231fa002c005018a004a002c00b174204740778c7104ba0acc0028c8101d6477c7cb86fc82870bfc0078009028642ca075c5f704e9004e009806b01d612841248c7e81d70014640811d01de31c4159800b174209748ef800d01d609d62fa816d191109260028c8100123ee2002c0ef18e2002c5d0811d04ba0acc24d91df081e1bf42f68da119120f8c0028670844b15540bd40ef80da04748ef800b17420184004822519023ee463f808d049231f407784a1074609a4131816d18de31dc644916d1f663e7418b82b70bda31e463481c924ed09261128c8100da002425780dd0056007c643860908664232077c225190201b400480ef190a12c480c80dd18e6007c0b6824881df002c5d08f97094202341128c8100da04748ef800b174209d40b68c89056e1c7c38187230bda00e40774275823a002c5d08009003e03742598c890be20adc60c8f52844b047416282251c7e321a112c11d044a18146794225857a31f408e82c5001209d412782250e7d0af630485270c12002425e873e849332243218866823b047463a416b89c205ac272865f1ea908a621c8474844f002c7cb8ba08397103c711411d85ca002c5d08c8302c204720dec259042a00e48348e2281e7198c4fb40efa2da31ba005c0ef0bda0924079800b18e903ce12481bd1912072c643801f00d2002418881cb1e7903be0e58c87045203cc63e81cb190e089c63885f5037a322400f80690012002c63a867b0621002e0798c7d037a32240e58c87003e002c6368069001203bc3038c8101ba31fc2cd849b081a12fc1d18c8507d616747e187c1099a455412dc04f1e81089e0de8c890396321c00f80690012093c12480dd09663204113867b235d09260e58c87045303fc08090fe81e7072c64381bd191238d463a8229020203ca114c1bd191212f40e58c87003e01a400480dc837b072c64381bd0bda17c463e824903d3040420841bd8396321c0f4822919023c8464181bd18e20af4637825b25990af61148c8103d231f425481cb190e3c8463d8407073e0fac3cf8fa5037a31c416082bd0202380c63a904918e6334c41d8c7718d20c0470f8c78857b04040e58c87048e3ba412f825b18e631d48248c6e837b0d6c47c81e918fa12a40e58c87045232047908c7b080e0e7c1f587a10202019c0058c6d22e631cc15e8253037a1ca48ef8c75049e37a4170435b83d2072c6438661003e01a4007861906b6013410e80330b9a37921adc1cb045232047908b0e83d307a42578c810453072c30541e98396321c11481cb190e007c0048fa08397002c63681e90396320413bc43f07dd072e0058c6d0012072c63a90a501fe3e9c13b860706b6322464284b70a46320c8238e411e6e31ba13bc00b18da31fc13b859f18f90d6e2be81cb18ea429463d800b06b6130c2c1843710620eb464185b91f6e105c4e1906718e1160e0e58c75214a31ec005858318d9181e25c8fa08b3f072c63a80ff2035072e0078009039631f463b84370102053403f80d10a3e0c3c00e86068397072c63d84cf809e41521adc00b18da167c64141cb873e100c24d8c77001631b40078009029a3e8c17f8c7907d21e743bf835a800b31f463882b300ce166c24b8679191212e425f8c7f190a02341d18e191f5e003c00481c1039631b4634800b17424ce43cf87a11f4a1c4c2678004844b322425c8c7f097e321470c83a3011a019c2cd8497044a31cc1588faf0e3f42a40e581cd2265182e33a8c868a4f149c8eb45fd8072037c0b0807518da098c0818c748b0b0acc00780090e221d54074914f099f0bfc0a64441874a)) (q (ReplayFast.packedGroup 6 0x182627e84fb006518168b68839043a1824302860d276d18266c386090c1d361e7ce8d8722d9183e8b68839043a183c9db4839887a20e26f1c98f05a226ea41cc839009a032c7a0483990723e7410e806923ca093c30691129073087441c824c9baf0e9c6eb4839843a20e41274dd7879e116a41cc4311071371e2e081d50b6d37062e286630a99122624490ba8a0f1adc2834dbb82b237fa6dcc6b3025e1d626d2c6a725aa4c2c2ae4da18c7e3d5a6c3c63b1071360e25c845a9aef13f409146099f6e1824018824e9aeb02247e5410b893203c408590049ad34b5c866816c98ef31dc7a44d6189ea14b2426c84d0005351e77b86771d411e6e04582b10f35350e4d589b10a6e269a679cfe104e133c637c839b062a00ea674ce0d0d4e43da540c1eb24d11f3e3e7919a91c333a44708a8099d3150c29c8a668b430e948d443ed8de21bbc1f642d9856e168416c4ce78d72109a672c4c90d09336e35792be99a70e948e74cd18d224902660c1f124d132e631d9280995f38bc74882571ca932962e381689933039c63a4c8d8c9e3552644c5c509ad321e2c685ba990b193c7364c838b1e2802640cbc302b2339a63fc157176524e649c896d02522a2263ec027026931ee09c8bf3026931e635492b098ef473c63044819bd212022c0ca5f129204bc56344a38112152c25185808e5712943954c7588ce12643a84a87a7ca04ac0948a8698e731cc6e886771bf131ce33d86751bad31c6354878298df193c5944c6d8d520bc42404b258a7e2c92635c64f12f531a62f4842f0bc931663278a9e98ab0afc15d8e3c8ccf199c57881eb12e511d6178847498a70d4c9b24c5183aa41ea627c56725952f060168bc0989b0d4c9554c4b84ba458260cc4a124e920c637c8830982f126c7794b838aea2e0a5fdc03727a511ee256847a974300ac5d04527833e149a2aac1910aa92fce27693dc91af100c46b4be7869e39ca585c6b316152f7e3589310978300646a1410d838a04325dac35125591a0632b868085a701941694bb182a63bea5d0c0171d352d362b891c295231724970455b85de4da21e8c55b2605029605283d094df0d2c9cc4a3781ee42ea1bfc0571f2108960ed8113033608921b9c37306fe1bca13ac275189e104c2058405189909d613a8a37083a105c6294a379daa108c625427584ea3b5a519d0b51d6d199e0f681f312a10b2e16586670cfd28860f88bfa93c3197c78c49c3849e45b42e585e4936b19549ce46158b8e3f4c30a498b849608ba4a6c6f90ae60d4c830827a926733c436649298ae63e22478c5c721ed219e039842a90c7487c15747b7a1121edc87c483d87f21b0c2768528907704ac8bf48318ae64f9a3dbc4ed0f6d206632b870084eb09d477247538c7249b23a6cee309c216da22bc12f0a150bae5bb866316f108de6f18d8702aa311a11ac56b0cb6115c1e48492824f095c10a8065051200fc0438753046e1c5c3a686ff205e214c11a82eb0caa049c7a747e38d8614ba3ebc327029905c62c98170851f0264788828e8e071c0c51b8c8c8f6f16dc79485ba8f63040c10747ad8a5e044478d47a18c4e23c23cfc34f02ee4d8a3c1cd9b06491dfe22787d70c891dbe0948a9c8ec71954548475b8d6243b23abc6b90eab1abc7f2473d8a721cf239fc7f509ad1cf62a18a210c7e165c51947398d6629ba39bc15502ae2ec239ac129025a2532394c3cf27ad1c7e49491ed0292455a381c097146e35a41448d748dfb0a241428e148c8724cc09581291505186607b80ba8c1712542b584610779181e37c92028c0714c422185fd895a11622e6c4a3228d167e0d980510361166e08b92de8b0b12bc2954583822605ea2aac113039e05ea293c0f709cf014405b44b7a716082c6ef44b3896612dc5fa82591b8112de131825717e512ce6dd8bf104ba36e2254c04d00fd117e85085e687670ecc22f44a7894e39dc71d825918cd129e4da8c2904ce383a23ad323111a0d7c08c91730651114e2e3863b1e0d11061aa81b0882313dc1fd852e880f13b45a543f195261adc5b186b915960fc429f87b716950fc64f386310d6e2d8c35c8acb0da2207c3b885c726b62d2c0968bb487db125424883a708c10fae3458d54875b381c9ed439f805e007409a435b9486132451743378a7e2d32009c013198232bc1418cb880c7018c0338ce886431b9c37783928623073c72242bda56a0af4672815f17bd0af60ac8153178109ee37c835321e909d6627841b18a9092632f84e0800b01b40024245820e3ce2114cd8318a1089e17392c08433196499041a9a0760bda0b6c64f273d05a632e85e882871a843518f74823b098c21541098dd21b9c245849301df03ec05a40eb869e425a074c65f21f5031e35486a1064102fe273816880eb12740e687a880770d4c1cb4013802639fc1438e2880270a241428e1a801f1ba473e400d81e241fa005c003001303e414982e0800f11fc8b84005843a3cfa001c00b1742453c0028003020631b400590708007320c0058ba10006108c0038c808007000c63e8523190a320c0058ba118ea004c638825d000a037c2c287c1000e320424e8599099a110433d91550cf231ec6438c7f1912031430183f0800f320c0058ba1000a041489e400398ea004c63882b300162e8412e80030e1a1e5c7d88227000e03ac122801107d9) (ReplayFast.packedGroup 6 0x20ee29f883a9a1b4d648d847b78ade1eda678c5710b8133ae198894c99c702cc2bc81b2998f1be4101803a929b080c8d1894d1061154696783288317062c2a84cc399c6331c23384651985331e757846b198d338e6648ebd08d23ac2670d329236608c40928ce097bb2f746e94ce1a25e4cac720481b86aa206a667d02d054d32fe8519386996f0a244c14cb3840a170205dc0f90175005600a8df89073005441c4c6d802a32da306c0150c19182600a86088c1f00543074c57802a37fa1bfc01506fd29be00a8a6e890300542404c05802a31b24a6c0151299117e00a845e8b3700542cd4b87802a2e1a5cac01517291c7e00a871e97ff00547dc4bef802a44825f3c01527f12f8e00a91c697b300548504bd7802a2fba5dfc01525652c1e00a927a912700544494a5b802a4b1a476c01520c509e600a8278918b005465948c3802a460a460c01517cd22f600a8cbe915b005487e44d1802a1342455c015230d22a600a9390914f00549cc48a5802a43c2450c01523c9220e00a915a9103005480c487d802a457243dc0151ffd21de00a90da90e7005481140dd802a037226dc01509b500ce00a803289e70054279486d8ffa1fca425c1eb06e116f600a80db277a16f2424c32b1aa9211e8bc868f26c1210e32f92f69037197c05982ac8e37046c7d145bf89922c1a213c5371aa90f3635b875486571b7c59042178c8217920cfc34f2211035e2e986ac817f09f42bc80b3017e0ea41d885be817f00541a78be700660cf4916406b802a489c879827d0c1101a60e78191040d017e293819f026a04e408b83cc804b00fc143821701361c6c93c4023a5a618bc6758e0e8043041c80940158046017c00a802121962302010c0250a0a008a00ac015004602fc012924b0dee17b489580d6802b005401280230042496c09d80bf00d601a44569259199e2f8a06bc05f004a008c19588a0819b0b9c09284268047008c43640b98df20d4c7e2402380464bd2036c6512341008e05f881b10e6035c42480b9024a212c0928023002a08f406682e1004a080c03640b9802a033417080250042210c1a9820319e2495c09d80250df2033400a90b10172196c90148438046005411e8021108604d442382331179035e01280d7004221f2424d24f004901b60368069096601ac5ee8d6d17d2095c92c481b915622a44398849004a15cc1a986310df2033400a80230de6197432d82e110ee02e4453827f059e42c4722881b114a18ec009487390f60cc4012802110e6035c32e8f5510fb4f84991487b82fa00540358069004204d415e4873819a0b840be8021002a008c11e813510e622f4425c85f109521ce00a8873004205f409a806d00d203341708023047a211411988830c76217c43e888110f61adc29f93f0917b01b40348d0917720974686487382fa21cc71f884a90e705f406682e100da01a40108015004608f44398135116f34645df82591a1922c635c92ea90e70b3c43948ab91560bfc19848ab804a00540358069057a00844558228915b01b492c8d269157080c09a48798ad2442a172ca5b1a690b765ec825717ad01be0af815919c5009601282e500de22b206cc4b317ba05840ab8d6d04ae2f62037c63f06690096037805f01ae03340358069004a083c91f80d917fe2fa46e28c0504b236fa06cc8ed117a151435f88c4804b48e401280d7019a0364103857306aa452c2d8911a81b301bc03480d9116e01ac16a8bdd17e90366012806f115a008416e887902a222ac06c8d351fea228c19a48ab80de017c458487980da01ac9e48d7e85bb009403788b705aa05640b088ad00d6357c7388334804b01bc45b80cd00d601a416e8879059a2f740128bf51abe05646e9402580de22dc43c82cd019a0b7406b80690046081c012881b033e036413f88aa81b301bc03680d902b2389c12c8e4681b301b40358d6b04b235ba012c0d7019a081c1a78c57115a21e406682dd01b201ac0348025002a008c19a90cb21c2196c05c845b04fe19b44618ce111550b96011801505ca01bc0368069019a0b7411e8844980b22b4010928b22890b96036806900de033417288ad116e01ac16a83351ce23014714924c9ce3035c066820f1146081a6acc34f1ab121a63118e4490c319749bb406f9ce2017c03788610c7e21a2037ce7110d246140378069088e0f3c22480cd01b24df42714e71915a1b2419a4e458d6e3912732c663153d391632786631265339e1738ce69c830d54059865f055d228e1aa865d21c10dbe451836e9c7f15bc43f48ad80d601a471f822901ae22b417f80cd040e01ac03482bd0322068403792550d4a26f2456c8ad25d24d6a71fc06b00d2491c15e4e358d7a1b6a714d25b248d388e32786630cf9387e1318c249c3718fc9be4e1983fe3f720f3c05903cd385635b86b91359186e35486a50d56483430d4b939726445a5efc2310e510be65ef82f90d2e1a7495e4e118c7e0f4c36b86e70dd244a2653c63f194e18fc36b86a10bcd383e32a91cc9c07324c1284dffa5fa4aca6fcd0d30a1a0dfa649c5cb043a1792466c467105522d645a88cc8ceb19d433d8ea6916b22d40c2817f1925379637c85ba8c0b18142544c97810e023464b410b8b3a042a6c3c34d068132de363852f18c21aac30749698932119c2668969013d20e627985168c1f1c2c65b460d8d5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e5c449483b898e3c1233ac65b0bc918be35683ab0a1a4b0a315c6950dbe3a4c41d897a8c4700bc1fd8f908c3b0fe436184ed0f5a440230bd02927d9097e33a8d46849b188c318825f049626b4125825f049a3dec31786310c42188c30b8e3f0c3a269c42389928c3b09343178e3f0c550936311863104be092c4d6824d0c5e092c310885e84bf18bc30e86210c4618c430b825f0496093442fcfa701511876310862f0c4618c430b825f049627c436f8efb13ae187230bc64f13e223ac3b0425f84be18c4317824b0c2e3bcc7ce862b22a5185e12f85730c6218bc42f887f0c2d217e79c8efa8c5718c4317862107aa14fc30b461d8d7218bc31089e90c3a49c45ef8f068c3b27a49b045a58dce1bac15343d58f9a0fe44db8fcf1e2d097e2d28efb049a097c31786210b8e18742b7885f02860f549e0461d8b4a2a7c32786df049618c44c989990a7e454a2d2c5a50c5e092c31086230c6222ec2d2824d0c5e15bc1258f96845f09f411745a58b4a18c430b86310c46092c48d89f1135a0b9c36f8b7a8b4b18bc475824b0d9204e419886310ec218ac30e89170b4a247230ec2e711ce2764094861c91cf04bc5c2890c8c5718bc47586310ec2092c35786211222269c4d786df221e18aa30ec6df15390936126861d1df5093612686310c4618bc12586210c3a22ee82f8b3f13ad1876317824d24be1bb443f862e849b093430e824d0c62266c29b89988c3b2a7c318824b11ce264a126ced5049a23ac317424d9daa18c412f862f0496007c310876111ee0b9c30e8b511f4e0fe47ba83b507ae186c126802d172a13d44c389d5123222ec48649878d5e14dc48b898713920dec6af48f78ec21b244888d4311ed187630e845493af0f4c4d689f10dbe2dd2315cdb91e962eb212fc62f13ae0f3c31093fd0b961ca432d825f0c5615d46e2462b8c5e275c26a862a93af097c516862f13ae1f4431182e30c5e0f4c3108da516ea26dc54d4b758d5e1b9417387791ce60bda4ebc62f0c42275c4db8efa93af18c4311825f145a18bc3578621136e36945ba86e50ef225e497789d69b4b188431789b70c46092c56a49b79faa1f32473c6b927e1187636f8e930c3a2dc212fc62f04be188432e88e709aa092c31186310ec23bcc4db8fa713ae246c7b489ac936f18c44d0425f84be0d44317824b0d9218847d38ed509da417c881887f0662050c3d686e907ea3aba367c1ed0b4d18ae4758ed484bf18bc3108fad04be197c26a8e0d1da9097e7d6862f04961b2431086cf136e0cbc6f4865d04a2239c105862b2106370c6e5825f1dd11b3e7d686211df6197478886cf213e161c2b38d4d1b4a178a367cfad0496222c3674fad849618bc3108fa79bd2368e1268f74992b05cc0194ba3a79632545d18da29f4b14fc5ab4fa18a8a2db26e2cdc504792b0636f8e930a6e2dc254bcacd0a6e2b020bcc179152d3e762bb8f978d860fe427687ad21f13e560178f9189ee3c6a7c6cad30a6e2b1a7c4c35303f22f941cb4f7b8dbe2b5a7bac6c323b13dce1aa865d1c820abc05692509ed30b9c486462f8c5e18c44e34f618cbe41aa7aec5c70d8613b45f9928d0796315a74cc5c71d313d4e07d931c908f211c5854f4b84623d2a423c231108e3d2e1da8b0e9e7f01548584f3d92523fec8584a258c9e195c5124f398d720b9c096853f23713cde10180a89e630f2c4564f2986aa446a78cc3c927f939fe07c84e698df39fc915494f8caa31ba489c05300ae06da385c03317b21c2a315c9130c56253a77dc6311df53c464f48631267a185a4dbc631136d3c1e3118b3e9dab18c476a4ee589f23b5a76ec3cb1dc93a661ec93fc9ce708c47394dbf8ae61be47bd4c4fa13e4c2c6df4b3f8c9e195459f4b758dbe2dd2125c63104963ba230bc62313ad120684f8c4f08b5092e31086c50b8e092c78384810bc2185c74c44819e0e092c2e386c5003e188476e848107f213e40a4852e9dbb474402d8edc8cdf045c871424b8c422c3c2e3801f1e0e114c1e288ab0496183a30ad2810dda1b9c58785c10b7610b430a424b849619ba783c62f138d3bee311899c9dc300c47704e738bce17ac3538f7293d318c43118e7313d13bde32e8480936f188c4db4ef38dbe27da770c02f003a3e6c32e8ee09dab188c76a89e89dd3188c4f94617809a3d043028fcf0c2d3b962e383df1c1d3abe8b58f8d09c51b3e7578ee50c562d8c3678b569dcb277436789e69d5f248431589789b8b00641ef8eaf0c42494c00f85e30d4e1a846e24ee39dae04d2770c01f0c4222845ec85e29dbb1b1411e8c9323b13b5e363928e929f07ac4a74ed5933a246c98f89d69d6f22ac8fe4eaf803e18842f585e507be2f6274dc6a91d3534f66218d3d02b6377a750c4a9254a17aa706c3d9224e383274dc0af0bc93a1e2e48c769cff181422343c3878622b273ec5670de539ce29b89d69ce344146cd4e4589da422487c8f271f5905c627a8170875b0bb41af80a9075938a6176835f075b4c8c44692cf0759383e2798be287ab0f54225804b0a3137fe1b180dc9bf30d341564ab18d4e147c5584dc586fe145a659c4db19660372636c14918d936fe2c39330851f19641474d778caa399a6b7c24b156135b60ba8d768cdf1b1430b8ab107ee19ba57ec4f7172916fe2df8afc9ad70b149754aff89922bfa6afc4c923dd) (ReplayFast.packedGroup 6 0x135c4ec4fb78aa21cca7d9c53f1f652c36368881f0f8e1ff42858efb129e191c5ac483b95d628e4596883b16193ece7d2850716b13ebe31d89b716dd29c68b98a709f5b151c29f8b0c9f4f19042f34e7d8df239f27cec27f06ee0d02240c6f90901378e32793729a3b159c2af4d0f9a3a2f0c12c8d0e8ed31da46f14f9793da14e44ed43cd879a3552306cbd90c190f361e683369f23024c04780cb23253d4e7a9908305553de67d5872505553bb630c8eed0b8130c60278f432771307e14a8cc696d7247c4e88099131d286e62d8c1f04ae30c23b4c2d514350a2e1458769201d2cee3138b6a952f355454b875496572cec29c8b2a90db113c4364a1b859e286a436d1e910da1e827bad3d923ea1e82564c4db0b81144e56485129ed3195c32a89849e9713542fe47218cae1c8231bc6370d0522ee33188ba8d13113c344495f8996131c4af4ced99da492279dcd8917d1166e019859b022214b2245d2fb00a203bc05a848b01a24b6a0e5ca2d1aa900e601c81ca9a1721346854f39879a3e9254bc6b70d722a5a737c5471aa9254e737895303e625d278cc54114552f769b18bdd0b0507661a381d90b05254e737895297bb09fc0ecc34103b20d1a39bc73724c20a245ee4f17887e1252788d2ff09253b4e6c48ed29e0f3b2c6f081571b093bfe00e8031012a183422e4efba5522d6275dd3f7054d2c5e77f8b169cdf07b40f58af29cd31bd436d4e61a1460aa41a14e5f82c237821fbc0dd09b60fdc2244e4791161b32713c51f0649387e70f8aa69a8b473c1ff8c239c4e14b230dc28706b50fee1fd861a9467308c51945bb8b8216ec61ac107096213825f6c66b094d2bf60ed852a916b22d45f6481190222bf40194c2d985a30d46a24bb99772095c5dd45859e7616142704e2781b63ea2651c4cb098e2732648c5110dda17a25d1c5470a8627b211bcea3046d1cde648873719452c5e58184c9162d22d645a82591745387e2648aac881f103c60d4e0b8ade3d526b9ce5502b235c260ecc1f080a307261eceef0e46038466445f18be217cc2fa8eba8be3393c2f88e5a984730f4611841d1cbd30f621184171839103e727840f1ca5304661e9263182209747134c3d9c8e387c70542e5987a09741724c3d9a4e05446b94a33984a398420d8e6e883f107c6124557984a39a42078e6e884b155c356441f9cc210247344419883e28cc2128419187928ce622841b1d69100e519840324fa3102752c3d909b9097e12f8efd1d4a19e477a4ead93a2113c4f244039d5a100c61e4ee9820a138a75bcebb1cb617d47684eb1849e0c9220fcec71882107c7584dc78ada446a41ccbd91d6d144e5fc88c707b215d432d91f725f6014c41c93f3016a034407d84611ef10a8e6e382a289df13bc28983a70ac53b5672091e724ce03a410f809300b60e9c4604eaf8caa2ae2743c4d525cd33862c3909f09ea3382739caa70a822ada70cc093011e463a706c3b70655368e74987549b0f2fe41ec93f3047620e26b4c093011e0ab2686c63b1b45338698592d8991b1bc437792a097cf1b243204b8385ae42941574ae98c8237a2572c2731ad12b261ec8878946b1b7c9a54a198c9e1d524f8c65b24fe4f5a4f4c8a102d1144e27790751d390dc61b889f10a26151c29f8545155e2b0c71f8ace8a2727c41b8853f16b2144c1b885450a8e27c44f48e3f164127a635c824d0d9a207c3b889e912e5144e1b8853f13e22d644f886b9049a13b42bb8513019a2a7a4f8c9f106e214fc56383710a8a151c4f8824d143215bc43f8ab294332f4436f8aad156e0f4c328861d0eaa1adc56649f1849a273e36f864f0ead26e627986ab13e209f411f92ed1b0d0dc65f38ad706e22f9c12686b90d96207c3b88b83153d0dc61b8824d0d721b2c40f877117ce2a7c56489b9146a4d0c4ec49b9849a1ae4365881f0ee22f9c54f83711a1a02a21b8cbe7153e093435c86cb103e1dc45f38ac916b21b2412686b90d9626e440f877110521e3419989cf1a1a0dc24e7c24d17ce1ae436589b9103e1dc4414878d19c246cc09288210d5e273c32a8e67221a278a4dcc24d0d721b2c40f877117ce26e45728a1926862a7a572cbe71372093435c86cb104a1e9c40f8771153e2b248d9932915d20494118857725a22fe41da83d315ca323456f4dcb8c9e18a26e2c6df0d5e1c026d2c5c71751351e2ef92669a872a147204cbf8c763e9a1b8d329236608c40928370992f1bec43043718aee0d5432e92d1197e0f4c9528cfd03c60dc416290e9275e0a9a646c073098e10aa628ce6d133130ae47b8177060d2f9e1268bdf8dbe323247fc08105ae47e447f4bc197f243dc5d6c13302622f625c2d267117a03a25c1d1b512f52dee04c8b7a946b2b2451a4b7b898e11ca5bac66313692d462048c44953b04ac096892e93e313cc13e922493d346d454f49d78b8e3a1a4d6c6b327f501ae8e5806a930f0d4470c45078c9e141a15dc0f1057507de07881f6914b23b445247cd8c761f32494c63b1ee9246e37c89288cdf1434337419f8ada067a0a1c63f028524660828c5091ef00bc5e048ed8b923c62473c089192d13c62788b8291771b7c8c44893a53223b2247c02f091d09e606a82788eff19443bf42278d72089a006c1c100190aee24d905c83ef07040fb421b8576086a3d7d3970f5d217e6158be6908f)) (q (ReplayFast.packedGroup 6 0x8c1e987b9041a093470a86cd103e209416c8709104e215c3b883d3049a155c113c1690d4e242208ec02307a61ee4106824d0d921fe40b486a70d424d544248629058a1b4440f88250ee21c24113885b023a2f7c55c8fc519c9047608e8ab690b729644348a9e844f1b444128709103e1dc442c885b10ba193c7ba8ce5044e258242ec9ff0caa339242dc22712e23dd44b9485997be2a7a424c02307a61ee4106824d0da2207c41282d90e12209c4248857934a26b44d74849849a008c1e987b9041a1b4440f82d9104a1c2441387711f8a29ec113891c904f265c54f8b7513391fe6126802307a61a1435c86cb103e155c5168a05161644945148d548f7318ec5874685945a1abc368881f0d0a1ee45858a11135a28323dcc9fb146a2a7a342c981146a26ba314c331195d155e3b886b9145a1abc4bf91b30eaa049437086df10f10b664cd82d9139912ae07f82ae83cb1abc55b8a23159e18a4366411d935a2b3a011c023112219741068371049a04740f28e7306a21b24357865515a61504264832b106a445c3dc87f883cb04740f2820d09563f2c2ab45ef86561fba2abc24d0d721b3440f87710d5e46cc092910d0bdd12ae44880230caa093435c86cd103e1ed432e837106a21154263832b234d115636484aa823b224432e837106a21b2497983df1d764ebc1da820d09ba008c12686d1104a1e9c08e8455156e2a9c413864f1571115608e824d0da220943d388910cba0dc41a886c925e60f7c75d93af076a083426e81e500461a142ab8455104f132c2158f1f04c6097470445578aae193c5804557849a1b4440f8771265220943d386c90cba4bcc1da84dd099610a421583e300e209642ab46858d72047410693f11671047612686d1103e1ed4448865d06e20d44011820d023a209c32a88490da22094384881f0f6a1b2426281ef058a1a12413c6c9155a131c413411d8caa079408e84558656115208ec6c91122079432e92f3049a1b4440f8655104a1e9c3b883b500461ae499484c7023a4baa0f2c02306e222441a8820d03ca294452b8a4f1e121504262881f0f6a197412686c9104f19543fc8f1e83cb0834011837111220d4412686b90d9a207c3da81e514ca197412686c914d6195425547f9858a07ba314c6510c51079612686b90d9a20943d3820d0046224432e86c925e60ed40f2892f12be219a0f2c1e5049a1ae436688270fda4e8c36744ab9ad607be15782a7012e0b5c9d784730ff221120f2c24d0d721b34106802311220dc41a88a77104a1c2440f87b50cba09343648c8d14d63c7c1628a9f055e0a9c711809705ae4ebc54a8473108a0ed464d40239122008c42b8281041a0dc41b3824d1162150465186d110b2209441389a510ba244442d87090fda19548ac935f136a1a140f281ef09564db2458c32b137e19544d14859849a1ae436688250e12008c42b8859058a1d844589295137d22c612686b90d9a20943848ce490b31ae401182e7041a224442b865d06e20d4415780970ec22164464891490b3093435c86cd103e1ed43b888210d5e46cc4d688491cce04946518879076a11ca42bc20d049a26ac4e686b90d9a207c16cc9ad13d5008e106889105020dc41b3824d23fe266c42b8859132a243c4c989970da21ae441387ed22b207940f786d1104e1fb426286551e3e0b640114891841a280c4fe82c5049a1abc4488541065622c45538e1f1f1522c62a0832b143e1d5a448c20d09ba2e8c50189fd01760b1412688b11122283c55b8943155a08cc26380991955224635c86cd103e1dc49a18891141522c65328c8d14ae29ac4584a03849a08345168ba314063632511c6b70d722b324fecba3041a093451689fd1406288c505ca2b0a820cac3ab8a0a9457283c35c92730eae0494370910d1475288e10684dd049a0b3c1198b8d1c4a288c2a087571c3d288e5c68a230eae2ab2511cb8d098e2dea501c4dd1616280c42484cb17363552501ca0f144628ac22a84c7173527f626e824d0d5e36345328a6b17260b3c4fe8541140529ae26393a314d52c2e1198b0a9b1b0934502ca051fa5323632a8a7690f321e44f149a39aaa1d5c4d5854113452e8e126820d174525fe942897e97473da43648331191a2e8c1958757134532367b48c8c92ff25fc6c68996991b13746aa884919462e5a4c1c1352361252632e82ae841b15bc43f856f06e21be41068351223508362b783710df208348be900d0c221d3444185c0841b3f7c1b886f90ade3bb43648331191a09344c1820d224a176c303420d945a0b8c1068948930733347188e95188a0a24131854713053f8632e8e0a9fbf093436483311d960dc42b786070bb64a327eaca73098e29fa646d2a5010247e407e8c8d07353f4e9428d549fa319743038351146e07f4102837902d242bc35483429f97193c32a8b010a822ce27e2c64f0caa27fa78cc53b1d2628563ab8ac692931d5c55e420d85c61d5c55984c70d5e1d5c41a87b91292285494683b504192dee3ab8ab694cb29dc2a08a648c5318a440f45ef8bde1fba4ffca9f12c646d455c49278d5e1fbc36f8b448d331f1c3da86af0fde1a541958503147225b45bd8b2c88af1a6432a8657124e115c4ff4a1f8caa195c78c8a1e9f731b0c5df4ccf9cce279a5aac68b207120ee281883a8c8f45cc66744d79df6253c3238ac316aa) (ReplayFast.packedGroup 6 0x318c66a8efd1bfa3bc477a82c300c203b40df8c74861719746df413780ba02a402a805d0c22246a02ec055004601742e3830b05b605a485d8137084b19741a882ad0126171c0b483e1a53e0f8209bc30b0cba01742e3816900aa0b6c04180230d8a093409b82ed2646115c212908f071633f48f992ce884b10942bd445786a239f418ac2e31aaa253c53a8c588617008c185805d80aa008c364805d062a19741a882db25e6190485d83df1c920ab4350809308ea2f6218ac05d00460c541d4c2ed06960d7c57386a123f90c5602e805500460e0c363837a80bb0154011824d0d92017432e835105b60c54979864101060ab46098e490d521a841af932306523ed47db901503ae39f4440859109ba225471b89ee80bb008c364888d04fe2d742e58fa680ab008c02e85c700aa0d4c22b865d055e05a4056811d0751115e22b8055804601742e385510cba0d4415382af02d246dc02a83a907c30f2c13e8e0e87530f841d4913a8aa3008c02e830b8b8e0c2a277c2ef13150c2e17691f31c51017602e830b023a0c2c22bc023017202a2185c0230d920c2c0f2c65d06a20abc0f286a10c823922185c6c90046115c185445f898e2d0222bc02300ba1b1c1a5837b85da0d7c9918a710aa215a4066c4ed21f239ac0664321a3622fcc27680cd873e3b8a02ec6c9019a01743208f7280bb017405480cc862b1904979805524a10c2e1a5835f15ce0c843508216819b008c36486c70696033432e82af03cb223413e865d08ea0d2c5d5835f05da093c7db860d00aa4bca066c6c7264622341af82ed1c0e0ca496784f525fa09fa02ec05d004602e61af8cc680bb1b2401180b9019a04e4377865d0df20d7c5d583970c3208143208fa701021a8402e847508bd033605c8be70bd502e60118f71019a02e4663830b062a438c79f9090819b1be401181e50cba0d441bd8e7d05da0d2c53880cc88ab0ea42d041e5876a09340f2442585da1094991437b86a20abc51b839a819b0bb41af9323259e3eea011c02308aa0dc41bd86c9019a33ac7bd82d9049a1abc3f78755103e222c9928456823b19741a9857702390dee011837b0151115e3688ad30a822aca22ac0cd05b211541268f7b1f1a355222ac02306e215cc9278a2d019a008c1b882031ef6093422a87550d6a222c31d861488ab355478c8ab286e70f5c1e288c0823b4ddc43584d707960f7c456827d054e0dcc42340cd819a047435c824d0d5e1b3440f87610fde0c1637086df13c50476182802306e2047432e856d189a0d540bb845726e205a40f384ef07c20ea44494305804602a408ec0230ae618a408e420da53e3cc208ec24d023a033435c86cd10421abc7b48cce823b008c2b9837102ee155c2779124819b008c106811d06f6033422a830510c221ac26b83d31f961ae417191a6860b28b435c86af234a207c41087712686151418244558046083408e837b049a02a435c86cb103a1dec36482e710c221ac22a84d78aee05a45d692d088ab218443583d307960f7c45489b908aa174c94b445590d637a445640cd823a083435c824d019a44321bdc02306e21b2467543059cce28ea08ec6610d720dec29f8305023a05a42e385c3049a1ae436588250fee207c3fe86610cba008c1aa82e308aa253c26b8efb04e64c644994455849a1ae4365881f0d5e08341738305023a05a42e1869f0b8e1984275845516623dd4597437b929e0dec8d3411d876a19840118371060a197412686b91b7e0b8c08e92811bd219ac1288685129e3bec4998e3b04ae39da342c6b90d9620943fb881f0f8e365422a8b2f0f422cc222ac6b91edd047612686cb103e1ed432e802306e231341aa8f350d0a253c34c8cb9165a115408e85be8d3319ac77d893318ca098c71c4685876a0934365881f0f8e365459a82e31edd198618280230d92198434283708d2b193c32a8b448d0b15b432e8c4d06aa371c435817708ae4bcc5ae81e70c12224a330c0230ada18a632e8f5506e10c1610686b9235a008c05483711236130c2ab88311026468c516820d0d720934366881d0ef628fc97582c5198e0d5c1829021181e28c42278a4a8aaf02a4101857306a630aa22bc56d11ee225c0bb937102d20f5c1e288a100d6217c454827d03c23a12113c12f23324b2436541ef8d2a35520c9c24d1aa9008e011822703262b1c7bd82d903de093452f8427825e336a0f7cf7b05b209343578947125624f448881ef124a1c043aa8233268107be1b883510cba39f44a084eb089e07bc44f894483df19742e38cb902d224ec1da853b1692175a0c9c22705b2008c12686c90d5e07bc55f8ac3156a132436f9191152e355433087cd03250b663278eae83df07bc113824d05b2295c942842685b304bc98f8cdb0dbe2b3a0f7c22706e209343648947127a250c488864f0a6e132436886851e3e207c41283510cba0b143da870903de388c65c8944844f093435c8023044e253c6d14227849a1ae4366881f0ee2083497782270c9e19544b14227841a093435c86cd103e1dc497788211b8a25ea106ca9f0c9e093435c92850ea90796368881f0f8e115c34c411d898e1152011c02307a61ee4106824d023a089c2a281e4844f1ae416c802307a6449412686cd103e1dc42ab82270d721b3440f8771268628b451487548aaf1ae41e99125049a2a7c5478a1885b3))) (q (q (ReplayFast.packedGroup 6 0x4bca314c65d0b9608e42f444f38d4e4a7c2794619873e486230ac56b1085128e36384a289af0f6426b45bf85e24aba2dbc3d3027d16b63608e688b430f644f84557a32219f4349868b0fcd0a1e1438e7a8aa3195c8bd880889e3178c2f2805b0c1d13be35886b31511063e7c2818e89b73c4426e44b78d8239c418f44a5800621341448d2e89470bc4943449589ba354a22bc39f09e10e6e37386ef0735114e2bb813303ce4f5221cc53d24d5109e1758cd91d120a1475444258a6e2a221f0c10109290f3627b803287870d7c7da439387862c1a1b1c0b306aa15e4897836303650dee29f89c086c7044c8714321a5e2438c97d43198dce0e5a17ad0a3029a0bd498743159fe237bc0d843078d5e1e143c38b550fdd0b062a48530857b00bc772422f8b9e13ba0a1c1431c2107be31d89b6837b18ec63741ab838e128a0d2c83d1c8904de37c8f3c817f024c05f405f80a2017a075c2ef1809033618c832880f30b3c14740778df203ac1af8c1f111901569e883e88047008c02a805d00ee01e42e3929f02d20f2c7c888ab1b49031e1aa8dc680f301742e3807702d2197465c8023049a0bb499784e91f5a0ed4368881f0f8e140c4a78e931aa901de02e80770b8e4d6c011407780ba01e402a824d1f5a28b418a86d1103e20943e3870903de20ea02ec0cd00aa017403b80c706aa04dc1e9939509ad04de0d280cd018e0d5432e805500461b245d381ab02d21a841bd814917b202b409b82ac8357031c0118ba7019a015402e835500ee08bc01688f706e60d8c363814909f2187a0d2c0c700460334364805500ba0d5432e866b0df6371c67781bd02d2191c35083351f6a3ca41aa865d1d663afc72a8ecd094a019416082bd034a06ac7d58d3c857b38bc02382ad055e332c19e8a8508d236bc7198dde837b031c066835500aa1b240118ba705da01dc12683b5045e05cc7ad8273037a39242e18b0d024a31e2116c1490f0501de02e80cd00aa1b2437d807710c2031e066805d015101de364805d00aa093406686fb01520d546e385ad0da2207c3e382e30cba355459f86b700ee0ed49794077929e36549f886551661017601180cd00ba015494691b117e60f2c0988ba110710176066807700ba015436480230cba15cc86e835523821b1c11681690d4e191c19a837b018e05245ec8321015a16c4156833d060d08b632e857321ba0d541eb822f005a05cc27c911325260dcc38f83f51bfe16c47ee407780ba033402a80230d922e84116834f05da1b1c15e86a7148e05cc5ec86a719061b1c1a7833506f62b9c26d83210b1a148c83e807708850c8664184db0b7247b41fa8876857b1b1c1a785730bd21b9c19a8ae706c62b241909204845b01741eb8055019a2e841a7802305da1b1c11686a717b205cc523422d819a0d3c2b980232226438c116816f00ba0f141eb86c700aa2e845df82ed0d920cd4573833d09b64e3c18e82bd0dce17042db83218b1a21da15ec6c900aa0cd41c982bc837b19741408401087a10e419a81bc845f197417683d711422f64323822e8397039c4b441bd9c5e3b0c62181bd0c8e395202ec05d0cba008c36386c925e6015432e80cd0ae60d3c01182ed0756424496180ad055e2a140db405d819a1f541268fad00b9033619083e10396008c12686af0d2a033488187d1024a0b8c66d87ef103e3e1a066c24d117e03342b482a705c644040928e6f07990f8619080550d920cd425b4321839615bc43f832103950f3666d8a7286430c84011437b866a0dea0e5c3e1004609340e583cc87c3008c12683cd129e316459f82270d6e19549f88962879b0f841e683eb8d1618aa1f0cc4f05c61d5435b89791536109c5ab43159aaa1a2c365881f21a2249c7068e928173316c50d8c0c80ab008c02a80b9062a171c31d8e4901521b1431d82030c290c5602a831507a62e0405c43a98d4e2eb49ea43158172008c126888d27d209cc7d983148173008c1af80b886f71a9c638411d8d6e3e8205cc05501720f4c3dc802307c20f4c3dc82ed06964c8c5389125259e0ca435186a1192102e602a807901720474560824d06f5047612683a902390f86446917326b90ea64a7933d18b104761f5811c872717a421e85e48173015471f80b900f201521bdcf39039714fc4a740b98172008c446813784e63eca05cc0551c7e02e41a8865d1cfa093418a40b981720154011834b17562234991827f005a1be48068ffd27c232ca05cc023026e02e208ec62b1aa902e6011824d017101e63e68faf08a601e205ccc4f00bb0b8c0e5405580aa1b2405c805d06f60e4c08e8d88872702e402e80a906f7246c61a883080bb02e402a80230d920dec32e835105b64bcc85d82ad012601746c48425054d01761bd865d1c160172153c4ed07963b5c0f2c3df079620e205cc05d03ca15dc02a8023017222fc84490f907be0f2c098883883cb017401186c906f619741a882a703ca4a0404985c707c2326a1bdc05d00461b1c176834b075236941bd41378df219741a882af06be0e4c7e8839680bb3eb402ac05d00aa047409b40ed8796486a02ac6c900ba008c02a81370cba4bcc18583b5058a0934176835f111a4fa4004937501da4cbc27486d1103e1f1c281894f1e3e16fc2638b2c81db137432e92f316ba0b6c04182810cd6093c3208e4924a2031c01a83891da6) (ReplayFast.packedGroup 6 0x2ac0e5c5991ca9031633d8e5881570e047298e57093a10842308e4f015632c40628dc301fa040c60d8e43006e0e8c728846700ea072c1638d4e874703f460d80370206390c1c08e53093a108406f83a3099a353c3df90e90e2e20ac140828507a10e8e1c08e5301a2118c23583e8818b021c03383811ca6127421080df01a2031400687bd099a118c233846b07d23942062c0c50702394c24e842106ea306c07f8e43056a0ac47258e3d07461f043df8fc30e2e121499c8e50890b0e0472980df08fe214c7028f6b05020cf427280a088ff118c2358d83074e39321d1c4210702394c06f80d1099a19ec23184671cb211fc72840c59cb6121426b40ab88c2393c72b80ab1cae39441d180f71b86070407c8e4300ce0e04729849d0842037c0628e3d102e1e6a062ce5101f203d41c08e53018a0a5c01ccc1b21d200e470240c587460e04729849d084249ba055c0f91c860e04729849d0842037c055870d0e261e5c3e280c5099a19e41ce84631b06396a055c0f91c860e04729849d0842037c06880ab099a19ec33c84631cb2396c23fd1311b0637c43008efe87d3234472640c588420e04729849d07d102ae07b8dc300ce0e04729849d08421f043de8fc301563ddc00640ab81f2390c07a8c1b0702394c06882b71cb602ac22d839d0cd220b2055c0f91c860ac471e80f518360e0472980ab08fe3dac72690e90189118623084d689cb06046d344d79c86040c07f84d19b8612d61ba8c1a88c30e0472986790cf6396c2308e5880eb306c01b80611c86021c1c08e53093a108406f84670396133414287bd1c7a35d403a8da7067a392a210c3811ca6395421184170816108460d8e4d1c9e396407f82a51c8619e472d41139a36044c728449181fe19ec7214485870219e4729446181a2413a1f3c5231c9d044e0be81811b4e044c2ac43d19ed638f21c0c101183604146e1837582c239521b2cc4b0bbe43a21b1cdc31836259c0ad8fa91a350a2e1a782ed02ee35641a3835704e60a2a193c60922a200ca190c6291bd218fc5ae4235847208ec3064201815a0aba0ffca9d12b204a453341fb922e04a44cc40bf950e190c283893480fb22ac193406b93c201ac897835519c6044c03e881b2602451203ec07d00d644bc1aa8ce30226024405f88690792429c19f9208817f01ac897835519c6044c04880bf15a22f640b483c901d309f401940bf86aa01ac0bb8ce280fb01ac897835519c6044c04886a30d4a1a84918807d114a05a436983cf172a190203ec06b225e0d546718113012221a447686d3016608d403e81ff02de134437d407d8d4248c4035912f06aa338c08981ff1036479c11c9083170901ae1aa865d01d201ac018802f003a3cbc5c2406b81d20d5432e8f2f016619748de80e9090a15e4248806b096a12e4743820100fa499c0fd81ff0642177c2ec900723ce3b544518365017e0cd45f183e71d461f52190c1ff1a8501ae1aa865d217248cc2d8806a81d307fc9d381ff242603a41ba88ed064103a6074810509c90c862bc886506c607fc909832108c10dd60ff863f258a351c6a1436383fe21a46a1432183fe02cc2bc835502ea13f47df81b51232075408a86bf24ce1ec435685d91c8107fe45f83630642177c8539267095a0dd40ff81f901b90dd619083630bbe429c11c823b06aa44bc671811307a24872190c8bf0af2390426b8375225e0d546718113016615e432e817706410dd632e908e86c722fc2bc83550cba37a4476869306ea006426b85eb0de623041c08362917f025406580d5234613921bac8ed06aa1a4c1ba912f0226338a1bac8ed047637a42bc865d06e9139607490a7079e13921bac37511810be635882f883db15d46c3418f825246d40f6818e9163193c32a8b008f1f14a429584f9035d17361d084690b9a1e3c04e41238d4e1aa409144a5894a342a456c01b20ed227e5ec93fc87f7244c11e402b80560fec40848978d5e2c7c8d348958d7a4dfa404c6571011134613e8ad109a22e12448c6e5267e1d5243cc4ed0d7e2e0469883cb1a8a1eb2135c627059e0904135934290d71b1476e82ed212119d633a802289bf3cb426f4869847608e4019411f8d5a088c08f8bee842b03dc98e4127842a095c09382b3048506de0db81b302264ea2433c52f0a5613d47ac48638dee00ea430c6391c91124604780950921217e32d92a290bb13b41e583df18ad216e37c88268eb31acc3ac485787f21b0c3d6484d89b20dea424c5450a7e27522c3c24d0d9913662c385671bc91196290851b0445114623284d908a112664eb937888f3434c8a2446589321194781447788ee11e2246c15f091a056466f484797d22f6c4238bb117a9211e5ed8c7f176d210e4218d7b1afa323c1dc8d789087055c6e88c9d1b9a0ee46e740d981b23042145c2cd051520f66248c8102be054c5f0483b810209dc07e93b289573eac255808090671b9c36a85ea904f196c786481d99fe2ff40a88d62902701840338c3e8ff31bac374800f036a073c9cd47e787b24f5a02ecbf900b91f5674b8ed10cf63b223e6c8330ef71ba48bb471f803e02540498ee711f91b2e2d782088d3f31cc6fb8e010cf23752117c27d045d1a1634288a08d330d5443146958d4e172411646939bd200cc11d88a4845b1b1c455822d00651a1612784a28cc3197411d862b87be)) (q (ReplayFast.packedGroup 6 0xe9c1d28e511c9e3d7c8718467081a3d5c1c983c71605015602c906f00f900e60228e4d19620004721825b183600dc02a817d1caa108c0af8d1b00e200e40624071891e0e9472890b71c9d00e60068dc300aa00040228e4d04b6306c72a815f1a3635cc81e86c703420444211817d196200dc038842f1c9e42dc728866f012a393c294837f0072118c9c040719c8632c42ef85db1c0a43a41578cb680ab0114726800104b6306c72a8d7302be4f7c68d404580020114200841b0102306a022ccb1001a370c02a809b008a41bc6038a84808b00346e1807118360184235906f013a0a0484e871d0f8a3c0c2cb8a85008a405c0e88d72808b00346e18387071e0a0484e87151c9601c40fc8a5b0142315416182951cb61bcc1ca88c50972065468d8e571ca201146d340a19c96039c04387a9039207146b88da70232428c17687d6813b0004170409b80aa306c7218cb1013611ac38c882b10a60a0414283d11c09026e60d83b51f861c445fd90e90136346c02b809d182e393c6b9851f2439027668d81111ae50156658846b0082015400b804d0096381468d809d0142390c9e788530e9e1c64008931a814311ac020800d1b8601c405087930782140472a40a188d6039c0068dc30e321f0482b84cd02fa060c2cb83111b4d02760008081086e39541dc8e4e80eb1cbc0b24071893e127472d88c51cad00360008375183600346b8814f1f82346a02ac0011e8100360068d1b02ba395201fc001010100361ba8c1b100200060558001196203d403a80cf05da0d8a000c0551cae01d46e183811ca6167424e842101be021c06184cd0f7e1ef43e187170e9601c40fb809d000200fc01b800d1c0a306c3928e4305920282038c0e31a3601d46e18071019e05f40c083e881870e04729846b01863932071c3811ca6015472b80751b86167424e842101be00f40c282c71c9a030c599809c818701c41c08e5301a2118c233920f1ca101d603a8d1b01fa027e60d809b82be395203ac0cf01a221ec65880fd183600dc081807100aa395c05586a50d5610841c08e53019604542aa8da7038e01d404d822106fe0e7404f8c09047a177c1408e4d08d642743ca83ba813f02ac06780d110f632c404380fd183600dc0818e430702394c02a8e57093a108461e82b50562392c19c8e3c8137033c068887b1962021c07e8c1b006e040c72183811ca6015472b849d0842037c8748e0517f630f4144870f056e1c5c72d88cd013e11fc72840758206390c06780d110f632c407e8c1b08420e04729805700b243a47028e4d17f60a247f4909c80e3015405586ab0702394c2a4807500e2369c2af86ed0de215ac04d8cb10302060c6e18d1b01fa040c72180c300ae01648748e05055e3934144846b1309030e055854900ea01c46d3809b1962060c68d811500aa3a74821409b80aa02ac2a480711d3a369c03a817d01ee370c0bf8d1b022a04f2038c0ab019e0bb40388cb101ea03dc1b1407189ae02ac03a817d067e38f4045833b1c96315402a8e57039a0b141428071183603f46e181851a36012c7b140718702394c02a8e57093a02ac35486a50d56108406f807100c200dc7778c990ea243a4728846b023e393203ac3811ca6015472b81cb01c6370c08180fd022632c402a8e570136030c03a83a31ca1026e06f83811ca6108402a8e57093a044c65880e31b8603f460d81031c8615fc01b87e10fbe1c4438b8bfb059e026a071c0ab019e0704725814501c50b1e2358b3320ad070602a8e570702394c0e081f706d2390c07f84b48383015472b81c10702394c2ce849d058d044e1c08e5300aa395c24e80ab019e03e407b8e431b8616740e08113028a392c1b481f7058f1d243ee857e828b046c18d814c822703dc07a896680cf05146b9405580ce03f46e180551c9e148c071ce5502ae35c202ac0551c9a03d465880410702394c2358c170f321eac38b80e280cf015472683811ca6306c0338e4f1caa0ee40898cb080cf148c6b940558702394c02a849f0936396c72782a50a46396403382bb9ae6306a033c3810922394a02ace5500aa02ac0338c1b02c235cc0af8dc3063640f468d406781561a9435580cb009e019c29783a51151019e05586a50d560c6c08d85231e35015605580d10196392c0898cb100aa370c07e88831c860ad403381c50392369c6b8814585da428a033cc1b006e390c043842101be0d9439140559c960dd460d804f1caa0dd460d80ff1c860ad40898cb1010e02ac21083811ca6033c065815d02ae346c6b885231f52393c4558067073a0152089c0f501ee1342055ce550226306c0558cb101ee05846e140ab8226306c72a80ab0702394c0a28e4d1ae60ee41f341458576032c06880ab028a370c4418113183639541c08e531ae6057c68d81110a4a148c28e83ab06fe00e472742bb88c60b1c0554145896a044e0898e4f1caa03f46e180ab02ae148c6b8411381ea32c472a80ab0702394c0a28e4d0226118c23393811ca1044e1c08e53093603f46e18e550156108415d87c10f7e3f0c3d587172096038e07a8cb101fa370c0718d1b01be033c04e811302fa06042a483e98b06369a0a2c0fd1b8603d465883811ca611ac0a282ba8073390c70280391fd2214a163c3811ca6119c728846b27023932089c0df019e038c04e8c19022502ae1c08e531cae) (ReplayFast.packedGroup 6 0xcc43bd8607013f0cdc12f409d909a097a038c5d900e1026e013802d18d901c60268f4124221814889833100d30004033c7671d6d018659d89ec80ab189c4e840398c0a00e4251802f125201340078fab1e821c9481480d1020243041a6865d0556182c139845b008a1dec336887f243e013c02a82eb150e350202ac24d017e34fa022cfab06e2010e5bb8001198627441208aba807300bc0138605009a003c01c86c7029222ac194803d86be0cd201cc00f06610096335824d16ee0bac3138b6b1f2e335a007cf4d1eae1afc37b8025001e1d940a4832c801f00947a686e70d7e3d5c9be800f192600e43028447007a22842958317230100e67ed8d9d0bc9003e012937d0d7e3d343738039001e3184433825b0bc5003e9be86bf1c223d343738039275224a437b93b51f56003c01f804d0e4a3d04908810127161a7a01fc5eb0bca0f5c12d80cb17b100e60128f4d0dce1afc70886f726fa111c22483cf007a4b542f2889b228a0094224937d088e0f3c35f8f4d0dce00f495d84f507ae1bdc37592d5007244542f286ab0a56003c9678f6c807b111c1eb83cf089212c427180cb10ce22845ec851d04461792012cf4d0dd21afc012803d1ac2437c85180251e9a1ba401e84f50aba1afc6b090df03ae0464a0283f307ea1b9c7ab830f23e62f6422d80a501b900f67a6802507e61bac35f8f5726fa00f41768bab007e147c0a4814b06264bf41a188a102f6010c419403f9e9a1bac5d582ed0dce3d2401f801b09e1010e43480a8807f3d3437586e70dee1afc9be852d26ce3d2427c85e500723db47f580a9261100f67a686f7065a3d5a01cce191ded0096012851b0a460fcc35f8f571e9a1bac37386f7007200f402b804d08962464423403d9eae1afc7a686f70dce1bac1f9851b004a00e41fa86e91c224df4021803d009e451403588f71eb23f045be403d9e9a1bdc7ab802500860cb437386bf0dd60fcc28d80390bc61aa4232852307f24df470886e9007e187c94c8235024635b46fd820b007a40d421a884680870094232823c807f034c0ed8123006500f63548139047a00f4049917300660ca419e8122807b3de47a9844a80730f5c2ec86ad015e0cb470c88aa804b146c29183f51e9a1bac37486e70d7e384437b937d0bd631a4394843107ae1aa401280391872165201cc20b270a4a444234025885e3d3437386f71eae148428d8523085a10c45b783a5097600e41e783d3007a31a4012832d0d523bac066403d8bb211e2012c025118500e62178f4d0dee21c437586e90dce148428d8523074a430c0ed8dfb0c3e0c9c11180258b9631a2006c48704924452000c001001a370c01c8e53007e306c72a8d7302be074468d903d0d8e009401e820f1f2636242768279258900f60068dc30072394c01f8c1b1ae639540af8d1b207a1b1c0128001022231ec0d08f2f008a05f402192010b5e395c2da8da7007a32c401b80e125e2438c72685cd1ca211dc2fe40458b6616d42d7928d09da120c13c874c8087384c0344025801a370c01f8c1b1ae639540af8d1b207a00e47298001008a134c0218025012237fa012c0251c8600346e1803f183635cc0e880391ca601142698001110238f415885af1cae165c72a815f1a3600f465880e100c2369c90081ab1ca2123c7a540438072394c0068dc3008a16bc72b84d50b2e0094721803f183635cc72a815f1a3640f408881d1007a32c407080611c961f5c56290ef056a010a022c00d1b8600fc60d8e5502be346c0008d7303a208240c88da7034605f4088803d196200dc07080391ca62ffc3c08e511e4a395c0d285cd21c63932012c00d1b8600fc60d8d7303a200e47298001004a1354269888120de00e4729800d1b8616bc72b8597007e306c6b98e5502be346c81e811103a200f465880e100c2392c3eb8ac521de3154021c0671a3a14c46d381ab1ca100960068dc3007e306c6b98e5502be346c81e86c70222074401e8cb101c200e472980010412426c0be8e4b158a09e44408ee91c7a417c01291451c0900fe01c8e53001a370c02285af1cae39547908e4d007e10fc21a8e591c9e4d1c3cc87911fae40a468d80431c0901160068dc3008a3f5c68d404f827204d408b8510808b395401c8e531e4239340068dc3000204940a98d7103a23d1c47a80450dd215e40278bff1ca1013e72a803d196211a4592904116550116092800d1b8639540a98d711e8e00040e89243276a00f40da8e13214500f60068dc31f5600f201cc0391f5600e40068dc3007b306c04f8d1b1ae601447f64039807a00e415d403d808a3934000825a807300f401c800d1b860744851814d005e0064000804f05ea29bc103404f83a20534013837d25f221f201ec039001a370c837809b1cb2007c65880451c9a0154038817d1a3600f4251800d1b8607443eb82ef013a0e9403e8e55009e057c60d409d9cb2007c0008e4f081a42dc72888bd17de013c6058c1b061217c425c8f668137011472680551a36000479a809e80e300346e181d10002384c1034055894600346e18039008a3934658800100b201c479a809b00aa024c04a8e3d1ca2409460d803701ce130c8a491410e32396c7e182a51c9e103c99c409b983600dc02c84c3074e0e947288e4f081e4fac7af4071808a393402c84a3007232c40068dc31cb2007c12580550062)))) (q (q (q (ReplayFast.packedGroup 6 0xc3c19840c580ae41e2061d1dd0bc902c61768fb68157423479383af0bd102962e485e881430354339409f8cb21c0204ec3612469025e016817881270d3415785a5016203a203ec12b0252294a038c1b30b3e003607d800c80cf07d498a85a680c30904000404d9a2a34a412c8bce8093409c56a403f8ae24b8a01ccc4704ba3a5a01bd2dd188d00c625484aa804308ec385401f8c9e195c5204011804224a4009800f0946000400f80370022092c7708b770bea012401f899f00723314018803300ae440c001812d13b500fe00880210002003c494824b16ee17d42f9802504c200fa024c0210946004c00f80111dc221a47b540398042009449480110496003c0008b770bea17cc01c803f987e311c1fa8670807300440108001001e24a41258b770be60bfc20080490cd63a0a018c6c70442389c1114011806e008400082ff004a10046228031002233340248e80806f00940108013003e128c363805317b23bdc7cd823d1156088c192851f08923fec22340118062009462280211252004c00f800105fe100410f82970d0a333475a803717f63c8c808870d0e1e3a547608fb10f220acc123824300220eec231930b1be2019a018c03900420094604801f0d8e004c01f801b006237a4111807d201a147c83e8107089100fe00f8021094624a4009803f04761a5477b403f804224a400f86851d6a00946048013047a403402b8671220634fc7688efb0a023b2a01cc021004a3024009801f09461b1c9728325063e3bdc17780eb047a421c37686ef00ae0fec43f89391a7d007e010800105fe00940488093010a023c04a801f199a31147408ec11b62038415c8039007e361476881c3021e1caa024cd9717f500e60128021125200e40008093003e3a0415c8c45011e333407080911b6202547608065001e00fc033871f0a463b2c7678545035500fe06a8021125219c201cc095003e035404988f30ce23b9a010c013004a100410e80210bda0fe468682ff102600e40488093011e025400f8ccd188a3a047608eb91b6203849df84a10f3a3f0c3968f651b0a0c7475581c51ef900e601085c700260874686802522260fe445081ef088900868b680138e52008c0078b43002627d436f83d516ee00842f586ed10fe276c01c8ead23d21fec89140398e52008c0078013004217ac376887f13b6179c2e586a90d4e00fc5a1938502ce1e7c01189f50dbe2dac48f8deb133d008600787290046004c4fa83d516ee1b7c01f898f13a20ed41e989db0d62008401c891f0432113484f8d5f13d900e627a856d02ee4e12010c9d1076a27d433185c5131e27940308ead09d637043bf809716d647a42be81670ffe201440187c90f1a1eec2848807024a27b40d6883103c6362c4dd401387aa1ca40118025001e004c27a82eb0cd6129c12986c71b35004e3948023001e0bac01280130cd60122009c7290046003c5b28b77007e004c0128ffd201a19c425390131386008408186e70dda21fc2e084ef0c4e00e2024c049009a319c1318e3a809b09a41328c1480933aa461d82671c5500fe00787290046004c0128de9069a48bc724865d076a0f5c1e988a10b86171c5bb824f0092025c0268ebb11ee00fc030cb4313ea274475686630f661912026c097168609cc149884513ea27440b688030f7611c4239844d1d5a132484f89ec809319746f4834d1c92171c12780230b862d0c1568273007e276c35889f511762dda01fc2eb17d9009600780250e52008c01f80138126023c009865d1bf1004e00f808f012645f40098884807f013402483d71e8610c4012800f04b603fc19883350d8e026c01f86e70dda1bbc61883971f46219a024c04d001e0cd401285eb0dda21fc394922f001e1bbc37385e70d5201340248f4100c20de4922834080c30cc4170835f072d01262e585c90046034408080ff01fa09fc22d8049036e04e45438c2d094a28ba026c025009a01842f387b91b3901860268fab004a1ca4011800f08760f5c12d80ff01fa015470380610dce1bb41cd85c10ed23a3c70e8e790c3632ea030c5e52502324c34a825080ab0d344a4404d9f5600943948023001e24a40268f4104b6179c2f5922f0dda21fc02582e1279e276c4c7899f025a3dfc252404d96ee034408080ff0cda4f3c03489d108624c2c6614039945a20d43fd919106b615444fa8ead23d1009601c804d1e82032c5ec80710bc61bb443f86ef0dce3bdc7b5889f145a181449480d10cda040481487251f56003c04e85c1036e009435b825f1582469c424402585d601540128ef880ab0d6c21380550992018204ec039009a3d040658bd900e2178c376887f0dce181449480d10cda04048148725001e2ddc2e0809e80e300e40268f4101962f6477b810101a2033c81487250c0a24a4007843107a6228410f90e300e248446eb80a116ee093404e80ab0c8602946a840ab826e02a2052c17b0c8635746998d371a0a34ac67b81bb05a502867a0921100d222341984071801e01347a080cb00720cd41e990e31142087c109843101a240a43928fab0c0a24a49088dd700d22ddc050824b1bc234fc6668ee71d023fdc74a40398c0a24a4026800f007210c404d8071014a3d04199921100d102960268431013602861b88b7680e3013401c8431013617841e9843b0c0a24a40078f410e4a40a4908807116ee) (ReplayFast.packedGroup 6 0xddc3d740e58dee3e4c0a681af01b605ac88d83bd0b7215ea06cc6f701ca05340d780d881cb00bc86083ff201a090a055c0cf01a240cc0a6404d9f264714032851f02e2447c37b86bf0dae039402680b5017a03bc07c90bf03f1019600c801d22860532026cf93238a0394851911f0a3e148c2b281712202019437b86bf0dae0d340fc837705360a7c0268d0f01560e2c15f866b0b7215ec231810b04b201cc7518d1682172f345e48bb7179607dc08541f984860e5c7d1817582364142072c38903a206bc07b8243041200648608f0f016d01060068171220204ec03286f7238a3e4c1b3884706f20e2441e824300de0ad412e8bcd17660c040e4804100a64cdc10a829705020a8430a8bbd0ae2086c0fb88e1155a2aa48cf8aaa8083447c5e48bc500060394020846902ea3e6c84683bd1796105c553417585021d4464c8497179604140b541718dee1afc36b91c51f2642041d280d501b612ec0b88175029a177c12181dd8712211a0bac4f90a5a046c06b4171915a01642cd413b8d7e003409d8175074a05c413493c282e3471495286f70d7e05c436b4175a38a4a9437b86bf0dae3e4c0d181719776349c0b08cfb0712177c121413b8d7e00347c9813b02e2068c5dd8d2702ea05840ac8cfb19be07443c781050d95068e111813882eb1bdc35f86d7238a3e4c68f8bbb1a4e34946908161077233ec0018389070a1e3c07b82430bba16aa0b8cbaf05ae47e425483ef1a32000c13c82891a1104ee09d8151810201fc0688c208277447c09d908d07fe473c06d815102723ea49c641519a3e2eec6938d251a4634a40ac859919be1144851854b19e904ee017839f1776349c0b0815919f606bc66f400d8092003207fc23d182103667fe809c801b00342828f9310f2028c09d80d909ba03fc0b88150818f031c054415196ae04b40a8417189962bfa0a8c539043201cc58e40d9a38a0d4c10185730dee246c051850510621634270810718a60c5426c8f9304a623fc35f86d709be177406c40ff966e03fc26e8b53098e01cc09681f7043104ee37b83531f26012489586bf0dae1884536807310f22a0c29e8d9114f2131c1db842b0f461ed43e381a31b2a140c285844d151a13a409281710ada158c84f8175029a23fc26e815080931bdc5a7403b91fe1bb4018400d8a0a17b47c986bf10f200ec02480a3001a4bc43d681dd239e3ea429640a386a61bdc6c840498a0a00ec79b85ed0092471435f84f90d561a9c7c9887904a6028c8fc84790276006c0da80d881471bdc1a98d91001b02a4418858d06a615cc48d92e321621384051800c83bb1bdc06d8ffd07fe3e22024c4f90dee3e4c28f814d1ffa3e2201dc03b238a0ddc1c48f930bda21e4035832104a20d4c32e8031114619ac0ee807303ee31946128241009107762f686f71f262acc751824104ce39d201dc5ed00d63e4c43c832106a646dc01d81a78cba13dc27c8869040200ca01dc5ed0dee1afc36b8f291f2621e4035832104a20d4c32e8031007614b40d381f903ba218a0d3c65d1f52053408d86ad0baa0abc6088243034e0a960ae84b280770d4c2f686f70d7e1b5c063806b0cba00c445184dd1f2621e419082510076036c25d84bf0c3e3c6c3d6811b1ee21ab413a85d515663a8c60882430482057c614403b818e3bac2ca81d5007509e669280031a42235c68f4269822231dc86942658d7e09920d8c3531f2615cc101891b036209dc851884684cf00ec6e4826702ba3f1c69642679b9205846144265970213b4698842f0445098e7c9825284c3107c60e841d0826397212fc457091509260168131022a2f72108cfab01fa096c108406f80de497461b406f80de0b92123c277020a211a11ec243091a08f40a982dc848722dc5dc826304ba342211ec48d24b908d64e382cf0a65088e27687ac829f210c6e98d7f029e34d2110cc031b76359a10fc4cf23f2440210ccc5d23f2354a109c12d05f1083e2f191130d8e13c422a8032809f0f642898ce900ae013a103c69103f7092c366404f809e14620fbc5430a7a2d4a0fac1fb025604b4487415198ba36640a88d5283df016409a85d321a507b687c86e92081076e0a18b81037621e20e6cce90045072e3e791b28137006404d41c78b8e36720e2c54322dd070e2e78d6e8383171c43041bd918e07b20ddc3d3054d06de27a8480836b0e0c7ce41ad887a2e0a0d5c1050b09069606985bc834719542eb41a18ca211b20c4c30d14e1061632b90d8830706f43dc407784060d7c03b8cc70c224cd20c0c1290311030e27589c700e214f40b3854e8057171c32e8de901863ee440882ed005505fe31c8b0e82fb43e43748f4c82f719440bcc6af112105b61a791d3192a4d8a0a5c6b3103208cc95b406d8b8a01b20a2c64f235504f6200862d00e63a846134137878a4742091c65d1c160d349f18f6102460f4c1ef864109ba2c5c75d85e522e61a8408f82eb0cd60cc47644123869a19749f18e0b1ad218a42f492f309e6093c35486a1023e0cc408cc1192205047e1af80b08233384c730852d1872187a084c109104d045e476869282270b5c04092a507c1043e167823319e64c4a07fc00f162503ee3138e9481eb198c52440eb866a3ac2074c7351259039e094897481c743dc011400f8c7e003a070c2410cfa155c40686870e7d037e09782f8819b)) (q (ReplayFast.packedGroup 6 0x5240f2806881430bb48fe803d13ad01a605192f280230bb48fe80110b9213b498380a3066a01a45d3886880d31b1c23a403d87a62e043e8801105da47f42e584ed260e028c363824f007a02c2008c2ed23fa172c276930701461b1c1a6806920be440c1e9813f0fa22e043c18011076605249d581350baa093c028811900e101a636382ed09da4c1c3c1814923fa172c2e480a30c82198411681c7152223ec05080688147197405182ed069a13b48fe93070bb235a40dd405380a604d2051c2ed0d8e13b48448b812202449437490410dae47f445685d50c321b1c9838ca7049e31dc7f880b0813b2e0409a408f87221bea03ec033272a04d2038c02304160cd44a980011bb236f45fb8ddb193e096423489d080cb4c1c016c14905e200b436380ea80a7014c1e9813880a7052417886c702720f644eb862e809b4654009404987ae0f1445583f90c76171c0e18810804b1b1c1fc81830c7623ac04d83c507ae070c0128f5111422dbc06584e2807f2d0c035937a805f0fd43b283cd0a5d00663618622801b15c470d865b0225000e001800d003200bc01f910713ba1bdc35f86d70c7e271c0178f93007e441c0fa8921009215c42b5853d009a26a44ef91b309961ddc3f686ce809b072c4d940498cb64c9a01fcbd1027100be01785970dee1afc36b863f138e13742a184cb173600fa020c041034500fe7c9876113661dbc490402f8dee1afc36b802f13de277435f928d03de46c2017c4ff027204b437b86bf0dae3e4c31f89c70a7a2e2401789a50ec229a2017c53d09fe131c1db8d531a9209dc9de8f71029a06ac4234019801a000c00c80a3005e04b47c986f70d7e1b5c4f78203106206c426c858f1f52080c48d82771b7e20c42be86f70ae6321c0d883530c7e493c2ee89c7018616ec038853d1312065c39b402f9f261bdc01786bf0dae2d4c4d389c9040606c432a84d9060a340a017c6bf0dae099431c887880331bdc35f86d70c7e1bdc35f86d700063e4c00c863910f2277200cc3530006003437b8d9100323e4c4d285970dee031c17d89ca803304b427f89c70a86165c37b86bf0dae18847c98463098a0edc93587cb0f4e10a41f18f9500324b0c24a4019938e118c2cb84dd1e5500364d080038092141400686f71f261afc36b8003024a098c00c84a90bbe440432181ff0b0209045198261095e42347cd893502d6198c9088e75185210747314019824a013400c80f9127243e424491008033013409286f70d7e1b5c7c98065003243e48808489019e053408d808e80330194131804d1f5630440298f930c8607fc00c853d00fa24fa00cc1410dee1afc36b91c51f560d343108f9304821aec00c839706ae3e8c18184f902361df435687f70b8617ec2e983e304c100661a680f7035e3d1400c802f016e0a6401f4065809a3eac131809c80a701347d58263024a3e4c0298c1101fe0a9499b8019035d014e7c980f9017602d46b2801909323ff40a6404d824a47140268389175e211c02991c5009a0ddc1c186bf1f26428c1a186ab02363c6c05582e080a74714026837707061afc7c9865d1bf2014c851827d06861aac354811b1e3605a403291be80a747140928baf03b9013602a8263024a014c07f92370696014c02682630dee48d419e8339013a01fc00d9362813b049407f40538dee47147c98053035e3e8c91a40539f260d2c851802d02364d8a026d1c51f2601348518052811f13e406b910080a70d2c1a3871b0689013609286bf009a248c65681530e05013627691010a5e334c29640039f26094c001402f816a02dc1a6903680071bdc35f86d7001a3e4c09d802f03460134001808f0bba014c78d81750a5d014e029829b1f26471435f81a309f202741c28351016a033c072409d9f26471437b809d035e3e8c1cb409d9f26471435f81a30a56211c07b80d8811f000c7c986bf03460134121808f1e361a9c12191c507061bdc07c82e12236197424485e8811f03e48e28389011e3e4c35f81a30dee006427c876527ea02d429481470cbe21cc84c905904ea3a8c6838bd302c2356a001cf93238a1afc0d1804d000603bc1bb83890706027432e82db055a030478d80e509ea13b406d816b021222d49678afc8213211c0ef85b912ba4ec40fb8d56818300b43b2811b2146030204ecf93238a1afc0d1804d000603bc1c183890dee1b5c8068ffd01ca006427c8765013a14a485185d30ba222d41c581090aa6136485e82450215042696d8595021216a4085c275185a255a077cf93238a0e0c1bb939707121afc0d18f950dee1b5c2ea809d10d23ff4072c14d108d027627c8fe680073e4c35f81a3009a1bdc36b82430006177407280ef0a5614a4355809c81df1afc7c981a301de4304839884681df1bdc35f86d70baa177c7c98f95069a46dc314823b177d039635f91c51f261e3c06cc3850b55027635f86f70dae3e4c82884f9029a06bc04e40038346090c0678003029a13e40ba40038486000c2ef806f048e09745e28bc7179a0ee45e5404d975e4a9416b808100fe12a41f780cf01fa00640a6814f04ae33e4689815719b900be35f800d1f2601040a8802e80830e7c09c83ff239e13b4611402f801a05c409d86bf1f264404020851f0a4603641a6804d1f26471437b86d701b202ac03290a3223e1594072802d005e046c35685d50486) (ReplayFast.packedGroup 6 0x8c0558b6313ce18d404886d1104a1c240358a3f1f922022058c0ab16c62b2c0068b69012202c44468ae516cd02c64f3800d16d218d404886d1104a1d7c118807304e20b5457740ab95962a4c4f380730d8a00345b4863501221b44412875f015608c4138826d047e0bb499782c511ca0b541678aef147e0d2c11c81a7023d02ae2e389e7001a2da431a80910da2207c200802301c627c45a583b5025a13046688900801b000c006863926fa02ac0588aee81572bbc006863913ce01cc35e80911d3244b459a8b61038a07cc3f5873102ca04940be400d93ce2d8c316809100e602cc006865b0ba2197459a8b67147e131c33182cf0d0620343d287f508561e841db8acb080e4d3a006c00315de279c16a807316c618b404880b516c21bd405584c3098e2cd400685710de630dc16f9007053a0fb2055c09115de279c16a80b516c202dc0f580ab12dd02de57789e705aa20543278b66816b132c4c640b393ce01cc5b1862d012210040598acb24da02d47508c62816302c454940b593ce2bbc16a8b630cba2d9c33582df0cc63aa2059cb6313ce02cc32e8a3f04d62a4a059c24105fe380c09e40b1969602445b081f30996364c04cc12d2239024620088e51e3a151c2a18b4b16d22d8435f937d251a174c42e408f850a0a2470b408d90be1902045c66313e9022642f8022810f07cc5a9408594fa24dc04c8a0680c308840ab816117d500f6481803d00c20d9c1b8824d0112023404380850ffe200c41087bb0fb207ec368868f0d6e23e404588d31e16238c8728ce111dd022e01e88eb17a2232c29d88dc810b1b7c01e806106ce0dc4357808d0116193c325868d1fc607ea030c03d00c2161c01e86b9115e00f435b88f900c2092c36882ed0a7e369446e406191720184042881f011e2a7c40f803d0d5e0244058924f0ace42b43f740918e82022404386550122213c86b818d024a23640de88ce8163207c3da87410112023404388e921ca02440c0884e812301ac467408f8dbe193c9d0803c810b207c3b88887113a21bc9a188ae80c322e440f89030ffa1f4c3b88741007a0214044808d010e022c32785070c9623e434d889d10de4c4c44382ed111a0d7c13e932f09e6237486b90c710a23564471403d811e22e401e806110ea018405a803d0112021c0f58129030e1d143c5926910a9018605a808701160b440c2876b0f12212a01ec091007a0224046808711c6214403088dd218e1f6c3a380b080c3242c05988ef0dea15bc03040b3807a214404780910112023404388e3117222740f8818b09d62374008818f115d024644e80b51216023c45c80910dea23bc86481f10e8a1e2c934886e81230d3404788b9016a242c04888ef219202cc146874311ba43747c187c9025e15ac76f88d3076e44ac4654091869a024448540b5807a2142059c28d27c502c686b889c8123159c14692e2807b242c0478091015201ac05880b306aa15b40bb81b3242600f40358085033e05dc473828d25e22a2c2b6835502ee06cc0cf8fbf0abe451435582af10fa1cca059c0b3016a02c6044808d016223ba05ac0b50ada23bc05b80b30176132446940bb86aa0224046808b1b6636a414c8293200248cc6d58db70cee36b436a8db4816f11ec3c040b582ee23bc0598089011a02c604388d3007a238c46e90e5219e431a055c34f21c102461a7828d21c1023e001890a802f005c63e403389da34c4276921b02620d3401984530aee004404789871126024445380a105520d848d1906523a5024627680ec811f0d345d080a1074a3c6c352930f17ca26f201ecb810aee43e400884ed0d7e1eb41d281310006018437a887106fe07040ed40338aee004427680912146236c0998131032e023c35f8b810a5e0e94030803306fe1b9c01e408f811e024446d813302622e1c0088ba9012204cc36186231151023e46d804323f202ac04780a311b6064400890a3008602dc05a408fa51a028c46d8191032e15dc021834d09ba02c48f38f61067a023a05bc043015619040518418816b19ac11b40b1820e137432f84da8157004485180910086275c574820c81470044198407d99da2072030c34d2235017e6c08c41008b0564761404387a6010a013c029004e01f2021c05f2202010c02b91251702417c00884ed073e48740888061008a14c46804045a1121ba48a68333251a2e0410582290c3a3e3c84486e9229a0ccc82f804480c32e04021910109da015c90e811100be004484486e9229a0ccc946820b04520404411405f8006028c5c09101008640fc118812521121ba4008861d09da449482f834d073e0cc4129877b0c2e1f3402f8603020a112c66186210baa1ab435a82e301561de441486cd00c22dda055c0b100e21d52051d10100862e0481f9125069a0a440ec407185fa3162021d0890dd2004405a914d0022187484486ed20be44045c080ab1cfe37e412a928d016a44941cf80430a624dac22c8603014614aa021ce7f0046010c03881071f8102d65c0905f0046422437480110c3a000c09140ab869a42243768b8120be44043748011055e3a7c2738527019e3ea411480ab00060cc411440b192ca29f48da8aba815745341994043865e010a030c9d100c22aea051c0d11001028601988a9233901a636381490b7e0cf4194403d845637e2008c03d002219741a68d690142))) (q (q (ReplayFast.packedGroup 6 0x36fc03580a8822724143f7410f800a14ec4828a14821b008c08688f117ce1f9a086c0230cb60934364800525e60ed4086810f0dbe14ec3688c85103d043e5638005049a1b24011865b25e60ed44e7810d953e2d64126936f0d9a207c3e3843882171a4435c82f714bd04262a3800482031b0436c403b86aa00ea077c3cb07be22aa06cc625000901de2a1800480130d7c054827b198e3cdc1a782ed111a4c8c0da800902e601dc76d40b3898e0012057c24d01dd027e32780d880f30044575406f875217242e583df02d9019e5a9812d1531016e20b8005800a01e4059937d0c722c72002c05b0202001403c8a6d09da156c44480670dd23b74844406780b601e45368b4f0165016e0808079016601bc02d8f9315b9016e03780050166040403387531fb618e42e388411166016c92984ed17c501be04f806f138e0b5405781090f0a2952084c6b30bdd02be03c864f1635027e03786b30656271c16a8a3d000a02cc31c8e99116101be059810100f22c4c00285c709da4d3a002c079163a040405980671fb601bc08490c100ce02cc7ed87530d82171c31c8841138e027c16f9195015e0014604410980ce02cc7ed81010b8e1d4c0378e350dd618e411c8e1905da13c2037c0b3169e1bac3748101138e019c7ed84a91082016c2e386390ea61b04889914502124c1c8488865000a045c558823505be01ba084c2ef1d36386410741018166000c03380b302023f6c11888410212042c4a588b3065604345758a611b72193c56f410d8b8e1af442e410b821229843598aa30202019c059832b1fb608c488886570caa285c0358ada821329cc58c810912ba042c55982e70202019c059832b23aa3f6a085c655144a01ac58241098212193c59041098d660cac3f787851982271a080c079163903fe0b3818080f329cc590864f00f22acc19591190fee1e844e34079964217b40598a730d66271c75186270c9e372c405867f05aa3e4c570406794e6040457086ed0dde1b9c88d8a2701fe01e437686ef0dce446c51382d10cb62c14359832b051e4ca44ae8f8300ce35dc082c177015501e637686ef0dce446c51382d10cb62c1459086b30c9a0cac55989c7046601e4176895d020a0a2c34e80ab1e262e643ac810d0829041616686ef0c9a322c17b83570eea2bb41a04101800602ca07bd3a3153102ce59186af0656093408280b30fde1d5c40f801315ad02ce59180f7016604144588f0f06e2004c414878d15be01ac4ad8a81138d03de59180b316461abc1958105162a04245578013103e1fbc458806b12b603dc0804109953e0934195875722ea339c4588231024a01ac5fc895b01ee2c22082c24d0d5e0cac3278dcb0eaa207c35c8013156504060088b0881ff08cc4e340f988be2c7207bc24d0a6e4c7c42c40e78026207c063c6af0fde1b8c36f80c7153d038e0738a9880bb144c062805c803f007c29b890480bb196c47880e30aea01741ec825e81e31abc7f1801281df195405d40ed98b249c46f140eba4263d9a072c0131c8d013605b85c705da2e9c026860e81b33d3c34e875a81870f2c05240b7847208ba04fc4a9254a17a2006c013103e1abc3f786e10019004e009809f002238fc0e682310186289c05b8a728187092c2a386d0816f07ec34586af0186206204fc0130022092c04f8a45039a195c11880bb1531027e12586d10a8202dc009801103f61a2c3578bd1039a00945828231144e027c53940b784961b4408e81fa802707ec35b824b0da23e9412586d100263eb2026c23b2462008a009c3f9009a0d34009865d0b8e022404d81371c3221a2024c04923a1013612588d503f61adc368804d1f4a092c0fd868b0d22004c36880bb04621abc3808f83016a445c2e38089016e14ec2118a39021e277205bca272626271a026c24b11aa1abc0fd868b106a1c24183801305fe28245318899153e10543908d8b1e0a19940df849f01e20d741cc80b68027004c125837b0da1004e12586d103f61adc35a80d91f5a3e941fc80e50c76171c0c1801307ae01340e185e1041d03960fd80d90d6a4cb206ccba704961b447d681fb0d6e3e9431d824b03f61adc3688fa51f5a1be406c8023176a08140fe902907ed036632f84d5169a08445b7409f8186027a06bc65b23f503269a98838818f092c05d40c39f06208410382f6818308c405dc1790d161a5c78a403d9b1e00f437f40b7807a1c9a05acff9143a0b544c840b394e60cac4e38a270466195c44b40919d6a2d4475c406785ce0b44829930d00cd00c641d86f10061019e0d48f00801b02445b4800d1622019c2828aee80cf00f4549809116d21b040068b1111be18fc0a1912d16962d84096853903e6026439787850fd2058c52a836d00ce169c2d181c9056a127406440ab81222da4006800f162102465498091049a02aa048c09106b228fa055c091147e0fc4366881f0ee2208432b86af05ee1a5c3804091812218c44f3409181222d2c055806b12de02c629f82268157008c1188b3505c605ec5b34091801a010c588400d93ce00345b4863501221b4440f8771015602c41189329152502c605589e7001a2da431a80910da2207c3b8802315264d0c51f806b236a25ba055c9e7001a2da431a8091159602ac54980b10046196c059896f044e2d2c071805d07b215d42e48011091502ce0068b690162) (ReplayFast.packedGroup 6 0x13740a6812882ab09cc0b3868882530cc46c48ec282471ba4185806b0cba4c8c0ce819b032a43545da82db194a32e412d84dd029a362462e8df502b6354a050c4dd029a048c75e402182e204141a7810d004202ac04a86a707621974050886903ce17a2086c10502e2060a078c10d025203c2091cec50a9636b207ec3d31d49018603082211b3e055463240838ade020c7908c451d96397c0af85af0b6a34fc3db8ecf0a1a014c6a681911d82048c2a58db081073b1c0418c4503263b2a041cec7010603f476585b91e0e06c42918eb8803f1b1c00f400587ca00120d8c40b000906be20480048357104c00241a9883a0012039c0730009069e3168004834714f4002419f899600120cbc4050009064e2118004831f14d4002418d8c6600120c5c5490af5061e2a48594830b152422e40ab8abe02aa0c1c561015506062b180aa82f7162405541798b1602aa0bbc591015505d62c980aa82e713ec05541718ada02aa0b6c5690155045e2b380aa80b313d4055405380b2014a04bc097049102de05b811681af15d406b416b8d861042024c65d009232fa0b2c5c70d8a007a071c4c902190216359808516fd023e071808f196a0a0c65e408f811e0a1a093c1270001038e70b8ca9050a3882006c00d01c50216006808481eb003407a408b801a022a0b1c00d12a505460068b76829f00344e2414d801a2c5a0a3c00d0ed105160068a8682830034175413f801a3b6209dc00d26f50476006938282270034483410f801a2bca086c00d14f903c6006896481db003452e40e7801a27e2072c00d148503260068afa818f00345a340bf801a2dca05dc00d16b502c60068a12815f00344be40a3801a2742049c00d133d023600689b0811300344ed4079801a25aa038c00d16f100fe006803e80bb003456c404f801a2932026c00d1541008e32d83c9014900867df80aa803f0bb4356401385aa2a92006c0b100260034010801e8027004c011801f01621b2405480a300f1008e00f80130022004c01181cd0026465c00f90c11f360322011c023003e03c4011805d0025008e00f80110025007e009804f0086007c4458013009e417c0118231145a01c200fc013009e417c0498022802702c4009804d003e023436f824d0112316454c84251aa90226009804d003e023432e80890462093432780ba811b19740448231049a4dbc54f86cd103e1dc405d917505fa2b0c16c812f00d6251a044ccb90219007e009804d0162023400f85c70111007e0868a9f0462093400f80ba811b1b7c02685c7002602c4126864f011a022604480939a1a0874494408d8d9236246aa404d849a039440f804d0d5e372c53a8a9e80e309343aa80bb2509013612686af01ca207c0268e930225013612680b101ca209438487f716a6004c0578efb158e013403589b5164e3224594404d8cd63bec00986c902720cc449c8d40802702c4006801300430bb42e3804d23e60eb2009c00d111a09cc176870506be4c8c1a58021015e1b248b98139017e384c0098023011a196c35085c908ea0ca45ec88a5259e0f74320856b21d60e2c04982430e0e3c5a009c6c904e602fc009881f0ee208c403880e6811b1b240468022804302c400680a905da2234991870500d609f40b98021004501e600680b10152045c1278e12801b1b2405883710df603b432e8079018e00342b590dc80f303b40588c59023a0dc4327810f12a22bc498f8078823b03b40588371002620a43c680af0c9e49a4333810f8caa193c0358b4481db0dc4009881f0ee202bc35788d5021d02c609d8bd10162235409d80af0d5e03b440f8771021f1fbc34b86df14964c4c94240ed849a004c07286cd0da223ac345810e816304ec78783710026207c076806b049a047409d8f0f06e2004c40f80ed00d609343578c6b18b202c409ecdcb16b104ee09d8c4f0279031e009881f004608c4063413d8276159c1b8924f00463e6c0db83708277008c11880af05c604ec09f8655027a46ac52f413d8caa04f209fcabd028a2d1209ec24d02f104ee009881f0d5e04ec6e58b448277195400640f1945a0032076d05f01d902be057824d0d5e3bcc4fb89910ca628d43aa881f0d72004c4d940af815e010c07640af815e277477989f70a6e193c0c940ed8022013a046c08d0ce902be07682ed0d9202bc09d80f10cb6417c1ec88c725e6004436391071b4a00b42768f9b06fd04ee09d80ed0026207c3578dcb13b104ee53a8ef301da004c40f8c5918a103c63b08ef301e203b61b880af93de0d2c42d8023134208c405789d2803f007c07641378aea0f6a091c55d0155047e74e80aa823b1abc1f587ee82370edc00241198d6620ba08bc65d069a0bb411c827d271e2234323410b8d66203a084c2750886001207bc2a30b81027e36f809e81831b1c8d486ac812300142f18419012217242e3908c809f043425480c1021a042c860804f251a0f7c4c1404f8216013c51686c90662093435784dd021203dc3688b971fc5042e364833106e2013c060810d000a3f8426e810b0bbe190420181171b4a1aac28a41178472005c81f84f30bfd042e26e824d000a3114763842301ed013e0608575009d03de086823101ee0934368881f0ee249c40858f7b05b21d52060c033022e0014060854714123f5434089a08183045c516810d049a030208bc65b06e2)) (q (ReplayFast.packedGroup 6 0x310400bc15f1d85004600a9237002a003400391b1220e053426e8d3b1bba0574761400797a2004400c8007251a02a2003c019001a005c2f080068033005c0628011801a005c02b8011002a0014276865d00660d3481f801923f20cc498381510c82036404880830049005e00a800d0b42005400f800d000a13b400b928d17e604d41988115260e0544320801c802f003400a80170036009626e814d1b023b0c0ac8157188201ec6ee401f806602a400f91a31741007e0068007251a176c00a80051eba0544198801d81b2020a00bc111002200142769181002e1bbc1a680c3003a0f645e090a31f5241cc7cf80db0c26124a00ec00d003e00746d280cd002e0014088801f003a1b0c3758015001a00940cc8fa920e6088c0d2811f05820282012c01f003a00148c081110d862f649e0401f802e1bbc00a800d0c5500760068005002e1bbc8c08111002a2f6410b40178022005c1ec83df0033001481e811121463ea409a80cf0031006e002800d0661006601991f0802f4224008c015000a13b42bb850f0022324435085c70081004600880570222143c04e4011801a00544eb850f0dda178c2f4857502da15bc27686410d861f8c0b5852d21a60dfc16083fd044a034c00840159c7e440c00284ed10ae00340a89103024a010c82f800510fe05b400b86b3002a0bf48d980b10466023200bc11d00da024c07686271cca038200ac6e1001a010c82f811d0ee500460c3816d0fc9003600681430d7e001427680110082088c90d900b0796036c7d492888023000c002832d03d9003635f8003000a2d3c31c85c700321b9c37586f502fa481c2f185e5004e0052002c0050286003431c82bd00222f44276821f002e4a345c090890c32440426e86ed0dd205b409a81092082481c8e786a913ae280418993c5254e0d2200bc005001a050c31c82bd000613b41ef83cb0ba620e40149217018216b482081ed0dd6009a006c00500061b1c00884ed26fa1b5c0be86e70dd21bac74d9253211239ac013932f0375001600884ed001a0f4c9528017001a00148d880530262468c0f2401787b204741e980fd02ca053403886df02a2190406c8c5f173a01cc0459190801b2e04006801109da005c37686ef0a2e025c09a401789da0044363800d23c617a405285eb0b96171c00d910102da2e04946800d0d8e04d400b814901360af42cd802f086e061c0a0866b03aa018200dc4ed00221b1c00691e310fe4bca006c01b000a004404a4005802200345f9801f0096015c02881330416058c00e80050986035c19a814f00e62fda00ec00d17e6004401281410cd60cd40a382df1d2d00160b1820b07be01c436f8035003a13fc09d802d08c615d432d813711e24ffc24984db02a212b408392a70cda00fc0028065077e06bc3c98bf5174a2fc438c885280cb37346f68ca10dfa03d201fcdf3011e03d2016c4dd010a379c5fe86e503521e34037401f801a0f7c880400d89da007c8d8800d27aa4114077806503c9003600f91072362029c008820b02c602f401684dd029a2e2c67f808517fa03c4006815f0ec500b6053807e803f1b1c276801f022a462c016801f826a0044276801f174200fa053c4ed0b6e009488183d3005a487204ac27f111901be688809501c901b60718a98800f013400380590466039a01fc6a900dd001e02c8657004200fc00386e100b20d3c02680c90d664d44372805d05da0b443c6876d00d902566c5810e80db0dac78040598042013a004c06d129a00840048330800f0414003403f9b7e02a2003c171000e025406580d301aa2e840868dbf17ad001e010834f274a05c400380590301001e036803f1b7e0d3c0b886f30042001c055847d0b6206cc053834f18663e04440400780da00fc0b88021069e1aac0b98f6d08b63e0443b81b3000e17a201fc17102f600fa036c021015100fe02c80aa804300fc32e806b00e2013436f86b3015a00840368c97017e031c05d8119089e47ac3f883b5023647a48e8815080db01c436f802100d600fc0568ba100da031c02686b3106e1f6405b816716be3d7405d40b7807e008403880ad0dbe013435986e50f1a0324073926903c63f641ab8e671f0615cc911844126b20172036c021009a01c4035803f02a2050406386df0c9201b2053c34f068e0d140f09134804302b45d0834f020a05c4010911b0df605e40bd85b10366029c06e40ad861602b408281710042261c0ba817717ad02b6185806b015a060c06340ad80d601c4056844f018d02b6056803300d615f40aa8071016e05440a085c5018e153427580ba816f32fc06380bb0236421486781a0815b00cc185806b015a056c0b780b7197e01c40948150816f02dc091416f80d60c2c0ad80710cba47440a886c70251056e3618151028219ac0ca40ad815a0556446932300d601c401f8155018d02b6035830b02b602b40a8865d1972474411c8cbf02470d3c1af8bab06e502b61a78123223619742f68191111a0bb45d580b708ea45cc1e1838b071a1c2c056869882470c2c03581230bda0504335816f032b13740a685ed0c82036477c416f82461ba432e834f03224c8c1af8bab016e05bc0ce819521aa0dcc52d8bb507ea4b540b4419180e201ac094c0c701ce21b402e4123861601ac0a88123025232fc0a64183899202fa094ccbf061601ac26e812882b7) (q (ReplayFast.packedGroup 6 0xb454c8a89009a003c29c82d5002213240358a7e803b008c0cf40178046005c0268057006e00d40078073031a007401391f900ee300201bc0050042016c02e4035802e07cc0168a98804f0b5400e801ba3f2006a00ec2d5031a00645d78d36803701cc61b4017802e00b4007801d03e6008c00280210035007600280230039005e002802d00a2010429c800500a2027c0224015833e02cc027401183e60dbc873400183120002005c0350001002644780668007002c4b6400180c6000400a801f00de020a000c071001e0004021807500c60b5474880031d1a447c00482d703d200f41de80f9002d000e0d881970356005c7458f21185d0006000808504a6016403680490cd601e474b8e91007e007c002818f1df500060078001048200440248059000603ea008c011007e003c16b8027195e1884002801500aa00740438079033e1cf432b8b8f222d009e7de8017002a01ea008c00f18121cec00890ab004e005c01f807e8023003c39d8c090002090401c8037002200fc004c081001212bc8054011801e000c02c806d008e1b9c3748679002e10cc7938010806f000401c80370bee48a2043c04b00f22e42042d17304a645b402c85a5008d0046257911f0021020e0cf80168103005c0c98c2e80ff064c0d88c3e80fb24e45e6407b833e007a009c07300423172001c003002500c600180e8800f00c40034079800602d203bc003150901d67ab800680e32254003406f8006420a036c5ad000d01a6001904480cb228c00340639b42001a030c0032711017e001938a80bb1b5c003405b8dea001a02cc6c1000d015e35f800680a7000c4aa405180062baa027c00315c501360018a628097000c16f40498dba001a023c6db000d01160018af88087000c57b404180062bd201fc63f000d00f60038f3501a218e4840403580060cb2019c003020603aa017ce6d101500b69be80068053002c4984027897a19c2012c639000d005e0038017000a492c7618021834601dc5a94017804a310400b80211bb9005e0018007004a310400b82ff172e009c0e8800524963d5c0a49213150a3b0c31e887b1d1e057c6648d3b05e6451412781271c59009e02f8025804a3774761815702ba360469d8111000a4ea2012c025002a000c00392371fae3eac105939b276a1fe40e981010c7a12da012cfd71f3234ec6c081531d85005e01080171bb900860b08ec2802f01146c0903d002e34ea007c021001e27bc77989a113ee193c39c400f800e003c01080070dea2d3c4f9802513a619540138ef32245009e06c80b30e12388c4fb4025800e000c37a8b4f13e6008c32d85710cd603cc971800513ba0d340d180b505be3a9a011c00f000d008600289dc803f001400ec007003a2a645a9801f076a20fc035865b148a21045b680d90042000c57a86b30e42198c5b8401f803a007c5a982131531007e32b8655148a01ac59e401d953225dc002800b025e007417c8023076a08c400f40239b72008636f8b70803f001c359817f16e22db436f86630c9e027c06c82f900b6464200ec64f16e1006e039928324d100660398bcc8017000c00389dd001e2bac16a818d0016006c925801d0166007c93487870f121d74384801900e609bc138823f04622cb4001800709861bd431c865b19e215c40118f3301ee4ffc61b81b10171007e00181eb15d500760018aeb03d6001c001800f15d60b540c6800b0c7249a43c487091df61a0a00dc00315d60b545a9819f00ee2882005c00700064df45a9800b0416067c6ea90831bed00660018007001e063457582d502724a9404082d7175e12a40bf8fcf00aa3bec69c88091245000e0018006802b492c0034011a6761372006c12d013201d2005c08715d5002661781a91d15001e002804d0012006c09f800b002a001c006801c8017004400a400980420052003cf93004e00947c9828100120d345d58019264600b49e280db003e3c3c0c28005004e1b1409c814506be223417681d706523f34014800b052a06e4003827d0b8e39240b489e923ae06b443593bd00c600d403e802f00e62f0c5e98bc905863262017c0b30145007e7c98009004e1b141a68bab00322234014829506be0bb4991802d278a075c1918d4b000a09f40c585c7003d00a69918f9300120d345d58019005a4f140eb8007000a009c09c835f00520e5c7d586f900923cea016c027264604840b2402986320aba013cf9306be22340a0866b00124c8c1a682ed000a051409c8d410312006409c86c700d20ca40eb93c4804b0044446827d069a2eac176823b0b8e183a00cc011004a045c00c4025809a008405780bf00221acc038813f0c9e1b943a3802501fe4c8a012c0710c9e1acc01080af027e1b943bc91b500b900760a28f4e802301340028021015e01c409f8011003a006c35987ef105e1fc43808f8310161fcc17f812f121a36e406f93ef05d21a6c3488231008e0ed4652922f0192044c0a881410c4247a42fc82cb02160e8401e401fa462183a00ec07100421acc03c8aeb1b961e145408088802302ec008801b8c9e01c2008c13f00420134057812f002100669278015809a001400c805900e21b7c05d812d00290066027804d000a04fc0a280158296039a008c00d1e9e0132006c2e700b9001e0e793c4800b00340028331001a005400391b1220e053426e8d3b0022) (ReplayFast.packedGroup 4 0xa003c005800100d6008c001803b00ca0054008400180260014004800300a204bc0078001001619740118139002e0064039800d000e017a00bc00503460142009c05300070014009800b0046008403280230346000a009c005001e0004005865d004601cc009800700ca04e403e4013801e00240058005004601cc00f81f3001a000c0cf806b0076004626e8012801700140078009009601e40058a39004604b40d1801b1a69002e004800f00f208cc32b800b00121dd417b86972231002e01180010c421d7c03982708013003c0048001004a2a6a004ce65009a0b542f6800908de0014732804d0c4e0b540058a990bda00240258061173e01940148a9f0c9e00bc33f400b9cca008c0d38009009a0b540cf863721cd00260028001007e068c5444003800a000a000c0050002005c09680510d66277416a802d00ce295409e87848003002c0168a99000207cc0264001802200241ab82ed005a003c02682d5069e005c092806900ae2a7c00e8a9b000219ac31383290cc63aa40198e00803b00b401580a88023001449c80168013001400b802d1532002401481f5025614e401882d5003a0042004c017005a009c0028a091512013400786570d624a140044027800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30684 : (runProg 6 (evenMask 217) (s30684,get4 s30684 0) p30684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s30684 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z799,(R Z5198 u90 90),Z799,Z799⟩,⟨Z1818,Z6791,Z1818,Z1818⟩,⟨Z2644,Z7488,Z2644,Z2644⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4238 u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1076,(R Z5375 u90 90),Z1076,Z1076⟩,⟨Z1961,Z6896,Z1961,Z1961⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7650 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R Z5659 u117 117),Z1358,Z1358⟩,⟨Z2151,(R Z7078 u108 108),Z2151,Z2151⟩,Z3321⟩,⟨⟨Z654,(R Z5058 u84 84),Z654,Z654⟩,⟨Z1642,Z6083,Z1642,Z1642⟩,⟨(R Z2425 u63 63),(R Z7252 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5248,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z6812,Z1835,Z1835⟩,⟨Z2666,Z7515,Z2666,Z2666⟩⟩,⟨⟨Z271,Z4322,Z271,Z271⟩,⟨Z1119,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6938,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7723 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z7100,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3384⟩,⟨⟨Z690,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z690,Z690⟩,⟨(R u1 Z1666 1),Z6713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7293,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3971 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z5294 u117 117),Z926,Z926⟩,⟨(R Z1865 u108 108),(R Z6843 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7577,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4494,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,Z6990,Z2024,Z2024⟩,⟨(R u121 Z3048 121),(R Z7757 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4958,Z493,Z493⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5746 u63 63) u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2259,(R Z7136 u28 28),Z2259,Z2259⟩,Z3452⟩,⟨⟨(R u7 Z714 7),(R Z5128 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1738 u50 50),(R Z6738 u28 28),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2506 u108 108),Z7412,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z5340 u90 90),Z980,Z980⟩,⟨(R Z1923 u117 117),Z6877,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,(R Z7608 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4646 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5597 u63 63) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2079 u120 120),Z7041,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7812 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z5007,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u93 Z1582 93),(R (R Z5822 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2345 u125 125),(R Z7192 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3517⟩,⟨⟨(R u71 Z751 71),(R Z5167 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,Z6755,Z1760,Z1760⟩,⟨(R u114 Z2605 114),(R Z7451 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,⟨Z2649,Z7496,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4268 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1088,Z1088⟩,⟨Z1968,Z6900,Z1968,Z1968⟩,⟨(R u57 Z2936 57),Z7687,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z386,(R (R Z4730 u63 63) u127 127),Z386,Z386⟩,⟨(R Z1366 u28 28),(R Z5668 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2161 u46 46),Z7082,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3335⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5065 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1649,(R Z6155 u108 108),Z1649,Z1649⟩,⟨Z2429,(R Z7261 u108 108),Z2429,Z2429⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5258,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1839,Z6817,Z1839,Z1839⟩,⟨Z2674,Z7520,Z2674,Z2674⟩⟩,⟨⟨Z288,Z4362,Z288,Z288⟩,⟨Z1125,Z5444,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6952,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z7732,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4927,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1393,(R Z5713 u117 117),Z1393,Z1393⟩,⟨(R (R u107 Z2236 107) u108 108),Z7104,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3390⟩,⟨⟨Z695,(R Z5094 u84 84),Z695,Z695⟩,⟨(R u65 Z1694 65),Z6718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z7338,Z2482,Z2482⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4062,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5308 u117 117),Z943,Z943⟩,⟨(R Z1869 u108 108),(R Z6852 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,Z7586,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4510 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5481,Z1184,Z1184⟩,⟨(R u56 Z2044 56),(R Z6996 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3071,(R Z7762 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4965 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5764 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2295,(R Z7148 u108 108),Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u7 Z722 7),(R Z5138 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1744 114),Z6742,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7422,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5355 u90 90),Z989,Z989⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7614 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4659 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R Z5613 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z7046,Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z7825,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z620 u29 29),(R Z5017 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1614,(R (R Z5837 u63 63) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2380 126),Z7203,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3528⟩,⟨⟨(R u12 Z769 12),(R Z5173 u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1787 u43 43),(R Z6760 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7464 u108 108),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z810 u76 76),(R Z5218 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1826,(R Z6802 u108 108),Z1826,Z1826⟩,⟨Z2656,Z7501,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5395 u90 90),Z1103,Z1103⟩,⟨Z1974,(R Z6913 u108 108),Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R (R Z7693 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4906 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5686 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R Z2183 u108 108) u122 122),Z7090,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3353⟩,⟨⟨Z679,(R (R (R Z5072 u63 63) u84 84) u127 127),Z679,Z679⟩,⟨Z1653,(R Z6495 u28 28),Z1653,Z1653⟩,⟨(R u107 Z2438 107),(R Z7274 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5267 u63 63) u127 127),Z864,Z864⟩,⟨Z1848,Z6832,Z1848,Z1848⟩,⟨(R u56 Z2684 56),(R Z7529 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z292,Z4422,Z292,Z292⟩,⟨(R u7 Z1132 7),Z5452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z6961 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7743 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z473,(R Z4942 u90 90),Z473,Z473⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5728 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7114 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3434⟩,⟨⟨Z701,(R Z5100 u84 84),Z701,Z701⟩,⟨(R u65 Z1703 65),(R Z6727 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2490,(R Z7360 u28 28),Z2490,Z2490⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5316 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z6863,Z1893,Z1893⟩,⟨(R u62 Z2780 62),(R Z7591 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4550 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1197 56),Z5492,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2058,Z7017,Z2058,Z2058⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7768 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4987 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1541 126),Z5772,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2320 u46 46),Z7161,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3498⟩,⟨⟨(R u71 Z736 71),(R Z5146 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,Z6746,Z1751,Z1751⟩,⟨(R u114 Z2587 114),Z7439,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R (R Z4188 u63 63) u84 84) u127 127),Z141,Z141⟩,⟨(R Z996 u28 28),(R Z5361 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1949 u46 46),Z6888,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7627 u108 108),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4672 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5634 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z7052,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z7838 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R Z7217 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3564⟩,⟨⟨Z774,(R (R Z5183 u84 84) u117 117),Z774,Z774⟩,⟨(R Z1791 u43 43),Z6779,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2619,Z7472,Z2619,Z2619⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z5243 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z6807,Z1830,Z1830⟩,⟨Z2662,(R Z7508 u108 108),Z2662,Z2662⟩⟩,⟨⟨Z267,(R (R (R Z4309 u63 63) u90 90) u127 127),Z267,Z267⟩,⟨Z1112,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1981 7),Z6932,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z7708 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4914 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R (R Z5692 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2188 u108 108) u122 122),Z7096,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3375⟩,⟨⟨Z684,(R (R Z5078 u84 84) u90 90),Z684,Z684⟩,⟨Z1657,Z6611,Z1657,Z1657⟩,⟨Z2459,(R Z7283 u108 108),Z2459,Z2459⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z897 114),(R (R Z5276 u63 63) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1856,Z6837,Z1856,Z1856⟩,⟨(R u114 Z2694 114),(R Z7563 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z296,(R (R Z4467 u63 63) u127 127),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5460 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6980,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7752 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R Z5734 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2255 12),Z7127,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3446⟩,⟨⟨Z705,(R (R Z5123 u84 84) u117 117),Z705,Z705⟩,⟨Z1734,Z6734,Z1734,Z1734⟩,⟨(R Z2502 u108 108),Z7398,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4127 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5322 u90 90),Z973,Z973⟩,⟨Z1919,Z6868,Z1919,Z1919⟩,⟨(R u62 Z2792 62),(R Z7595 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4575 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z5508 u63 63) u127 127),Z1203,Z1203⟩,⟨Z2071,Z7036,Z2071,Z2071⟩,⟨(R Z3119 u122 122),Z7800,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u12 Z555 12),Z4992,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1558,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1558,Z1558⟩,⟨Z2336,(R Z7168 u108 108),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u71 Z745 71),(R (R Z5153 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1755 114),Z6751,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2596 114),(R Z7445 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4206,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1047 u29 29),(R Z5368 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1953,Z6892,Z1953,Z1953⟩,⟨(R u56 Z2888 56),(R Z7633 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4707 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7068,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3306 126),Z7848,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z5050 u63 63) u127 127),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1638,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1638,Z1638⟩,⟨(R u126 Z2394 126),Z7240,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3570⟩,⟨⟨Z787,(R (R (R Z5192 u63 63) u84 84) u127 127),Z787,Z787⟩,⟨(R u107 Z1799 107),Z6785,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2635,Z7482,Z2635,Z2635⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z5201 u90 90),Z800,Z800⟩,⟨Z1819,Z6792,Z1819,Z1819⟩,⟨Z2645,Z7490,Z2645,Z2645⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4246,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,(R Z5377 u90 90),Z1077,Z1077⟩,⟨Z1962,(R Z6897 u108 108),Z1962,Z1962⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7651 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1362 u28 28),Z5661,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2157 u46 46),Z7079,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3322⟩,⟨⟨Z657,(R Z5061 u84 84),Z657,Z657⟩,⟨Z1643,Z6111,Z1643,Z1643⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z7253 u28 28) u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z5251,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z6813,Z1836,Z1836⟩,⟨(R u56 Z2671 56),Z7516,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z284,Z4342,Z284,Z284⟩,⟨Z1121,Z5431,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z6942 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7727 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z436,(R Z4921 u90 90),Z436,Z436⟩,⟨Z1390,(R (R Z5707 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z7101,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3385⟩,⟨⟨Z691,(R Z5090 u84 84),Z691,Z691⟩,⟨(R u1 Z1672 1),Z6715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7294,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z938,Z5296,Z938,Z938⟩,⟨(R Z1866 u108 108),(R (R Z6844 u28 28) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z4498 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5469 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z6993 u28 28),Z2030,Z2030⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7759 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4959,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5748 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u12 Z2260 12),(R Z7141 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3454⟩,⟨⟨(R u7 Z716 7),(R Z5131 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z6739,Z1740,Z1740⟩,⟨Z2507,(R Z7413 u28 28),Z2507,Z2507⟩,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R (R Z5351 u63 63) u90 90) u127 127),Z982,Z982⟩,⟨Z1924,(R Z6879 u108 108),Z1924,Z1924⟩,⟨(R u56 Z2826 56),Z7611,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4647 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5601,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2080 u120 120),Z7042,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3181 62),Z7822,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5008 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u93 Z1591 93),(R (R Z5831 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2346 u125 125),Z7197,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3519⟩,⟨⟨Z758,(R (R Z5168 u84 84) u117 117),Z758,Z758⟩,⟨Z1765,Z6756,Z1765,Z1765⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7452 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),Z5210,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1823,(R Z6796 u28 28),Z1823,Z1823⟩,⟨Z2651,(R Z7497 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5390 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1971,Z6903,Z1971,Z1971⟩,⟨(R u57 Z2938 57),(R Z7689 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z387,(R (R Z4731 u63 63) u127 127),Z387,Z387⟩,⟨Z1368,Z5670,Z1368,Z1368⟩,⟨(R Z2162 u46 46),Z7083,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3337⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5066 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1650,Z6331,Z1650,Z1650⟩,⟨Z2431,Z7265,Z2431,Z2431⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1844,Z6818,Z1844,Z1844⟩,⟨Z2675,Z7521,Z2675,Z2675⟩⟩,⟨⟨Z289,Z4364,Z289,Z289⟩,⟨Z1126,Z5446,Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6954,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7739 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4937 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1427,Z5715,Z1427,Z1427⟩,⟨(R (R u107 Z2237 107) u108 108),Z7105,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3425⟩,⟨⟨Z696,(R Z5095 u84 84),Z696,Z696⟩,⟨(R u65 Z1695 65),Z6719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2484,Z7348,Z2484,Z2484⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R (R Z5309 u63 63) u117 117) u127 127),Z958,Z958⟩,⟨(R Z1870 u108 108),Z6856,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2744,(R Z7588 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4511 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),(R (R Z5487 u63 63) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2047 56),(R (R Z6997 u28 28) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3092 u64 64),(R (R Z7764 u28 28) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4979,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5767 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2310,(R Z7154 u108 108),Z2310,Z2310⟩,Z3472⟩,⟨⟨(R u7 Z723 7),(R Z5140 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1746 114),Z6743,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7434 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z992 u28 28),(R Z5356 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z7617,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R (R Z5616 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2089 57),Z7047,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z7827 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,Z5019,Z621,Z621⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5845,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z7204,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨(R u12 Z770 12),(R (R Z5174 u84 84) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,Z6763,Z1788,Z1788⟩,⟨(R (R u114 Z2612 114) u122 122),Z7465,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5220,Z811,Z811⟩,⟨Z1827,Z6804,Z1827,Z1827⟩,⟨Z2657,(R Z7502 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨Z1975,Z6918,Z1975,Z1975⟩,⟨(R u57 Z2942 57),(R Z7694 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4908 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5688,Z1373,Z1373⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7091 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3359⟩,⟨⟨Z680,(R (R Z5073 u84 84) u90 90),Z680,Z680⟩,⟨Z1654,Z6515,Z1654,Z1654⟩,⟨(R u107 Z2440 107),Z7275,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z875,Z5270,Z875,Z875⟩,⟨Z1850,Z6833,Z1850,Z1850⟩,⟨(R u56 Z2685 56),(R Z7557 u108 108),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z293,Z4424,Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6964,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7744 u28 28) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,(R Z4947 u90 90),Z484,Z484⟩,⟨(R (R Z1445 u76 76) u84 84),Z5730,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2241 107),Z7116,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3441⟩,⟨⟨Z702,(R (R (R Z5101 u63 63) u84 84) u127 127),Z702,Z702⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z7383,Z2495,Z2495⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5317 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1894,Z6864,Z1894,Z1894⟩,⟨(R u62 Z2781 62),(R Z7592 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4551 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1198 56),(R (R Z5493 u63 63) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2061,(R Z7031 u108 108),Z2061,Z2061⟩,⟨Z3102,(R Z7792 u108 108),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z550 12),Z4989,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1542 126),(R (R Z5773 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,(R Z7163 u108 108),Z2323,Z2323⟩,Z3500⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1752 114),Z6747,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 Z2589 114),(R Z7440 u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4190 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1023,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1023,Z1023⟩,⟨(R Z1950 u46 46),Z6889,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7628 u108 108),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4696 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5636,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2119 121),Z7054,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7843 u108 108),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z5038 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1634,(R (R Z5852 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u126 Z2390 126),(R Z7223 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3566⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u107 Z1793 107),Z6780,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2620,Z7473,Z2620,Z2620⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),Z5245,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R Z6808 u28 28),Z1831,Z1831⟩,⟨Z2663,Z7510,Z2663,Z2663⟩⟩,⟨⟨Z268,(R (R (R Z4310 u63 63) u90 90) u127 127),Z268,Z268⟩,⟨Z1114,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6933,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z7713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4916 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,(R Z5698 u117 117),Z1379,Z1379⟩,⟨(R u107 Z2226 107),(R Z7097 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3378⟩,⟨⟨Z685,(R (R Z5081 u84 84) u90 90),Z685,Z685⟩,⟨Z1658,(R Z6675 u108 108),Z1658,Z1658⟩,⟨Z2461,(R Z7287 u108 108),Z2461,Z2461⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),Z5285,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1857,Z6838,Z1857,Z1857⟩,⟨(R u114 Z2695 114),Z7566,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z297,Z4474,Z297,Z297⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z6982 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),(R Z7753 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4954,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1485 93),Z5736,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2256,(R Z7132 u28 28),Z2256,Z2256⟩,Z3447⟩,⟨⟨(R u7 Z707 7),(R Z5125 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u50 50),Z6735,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2503 u108 108),Z7400,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4129 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z974,(R (R Z5323 u90 90) u117 117),Z974,Z974⟩,⟨(R Z1920 u117 117),(R Z6870 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7596 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4582,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,Z5587,Z1222,Z1222⟩,⟨Z2074,Z7038,Z2074,Z2074⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7804 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4998 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1574 u29 29),(R (R Z5788 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2339,(R Z7169 u108 108),Z2339,Z2339⟩,Z3506⟩,⟨⟨(R u71 Z746 71),(R Z5155 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z6752,Z1756,Z1756⟩,⟨(R u114 Z2598 114),(R Z7447 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3741⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4214,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1049 u29 29),(R (R Z5369 u90 90) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1954,Z6893,Z1954,Z1954⟩,⟨(R u56 Z2897 56),Z7636,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4708 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R (R Z5652 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2126 121),Z7069,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7849 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z647,(R (R (R Z5053 u63 63) u117 117) u127 127),Z647,Z647⟩,⟨Z1639,Z5977,Z1639,Z1639⟩,⟨Z2396,Z7241,Z2396,Z2396⟩,Z3572⟩,⟨⟨Z788,(R Z5193 u90 90),Z788,Z788⟩,⟨(R u107 Z1805 107),Z6786,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2637,(R Z7483 u108 108),Z2637,Z2637⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R (R Z5204 u90 90) u117 117),Z804,Z804⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,⟨Z2646,(R Z7491 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z194,Z4248,Z194,Z194⟩,⟨Z1079,(R (R Z5378 u90 90) u117 117),Z1079,Z1079⟩,⟨Z1963,Z6898,Z1963,Z1963⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7663 u108 108),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),(R (R Z5662 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u46 46),Z7080,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3326⟩,⟨⟨Z663,(R Z5062 u84 84),Z663,Z663⟩,⟨Z1644,(R Z6131 u28 28),Z1644,Z1644⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7255 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5254 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,(R Z6814 u108 108),Z1837,Z1837⟩,⟨(R u56 Z2672 56),Z7517,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z286,Z4350,Z286,Z286⟩,⟨Z1123,(R (R Z5442 u63 63) u127 127),Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6948,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7728 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z440,Z4922,Z440,Z440⟩,⟨Z1391,Z5710,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z7102,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3386⟩,⟨⟨Z692,(R Z5091 u84 84),Z692,Z692⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7309,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R (R Z5297 u63 63) u127 127),Z940,Z940⟩,⟨Z1867,(R Z6846 u28 28),Z1867,Z1867⟩,⟨Z2740,Z7581,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5471,Z1182,Z1182⟩,⟨Z2041,(R Z6994 u28 28),Z2041,Z2041⟩,⟨(R u121 Z3059 121),(R Z7760 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4961,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u12 Z2261 12),Z7146,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3456⟩,⟨⟨(R u7 Z719 7),(R Z5136 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1741 114),Z6740,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u57 Z2518 57),(R Z7419 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R Z5352 u90 90),Z983,Z983⟩,⟨Z1925,(R Z6880 u108 108),Z1925,Z1925⟩,⟨(R u56 Z2829 56),Z7612,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4648 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5604 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2081 u120 120),(R Z7043 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7823 u108 108),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5010,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5833 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2347 u125 125),(R Z7198 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3522⟩,⟨⟨Z762,(R Z5170 u84 84),Z762,Z762⟩,⟨Z1768,Z6757,Z1768,Z1768⟩,⟨(R (R u114 Z2608 114) u122 122),Z7461,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,Z5211,Z808,Z808⟩,⟨Z1824,Z6799,Z1824,Z1824⟩,⟨Z2652,Z7499,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5392 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1972,Z6905,Z1972,Z1972⟩,⟨(R u57 Z2939 57),(R Z7690 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4732 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R (R Z5671 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2171,Z7084,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5069 u84 84) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1651,Z6359,Z1651,Z1651⟩,⟨(R u107 Z2432 107),(R Z7268 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5264 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1845,Z6822,Z1845,Z1845⟩,⟨Z2676,(R Z7526 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z290,(R (R Z4366 u63 63) u127 127),Z290,Z290⟩,⟨Z1127,Z5447,Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z6955 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7741 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4939 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5716 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7106,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3427⟩,⟨⟨Z699,(R Z5097 u84 84),Z699,Z699⟩,⟨(R u65 Z1698 65),Z6720,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,(R Z7357 u28 28),Z2488,Z2488⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5312 u63 63) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1871,Z6858,Z1871,Z1871⟩,⟨Z2772,(R Z7589 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),Z4536,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,Z5489,Z1193,Z1193⟩,⟨Z2052,(R Z6999 u28 28),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7765 u28 28) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4981,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5769,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2316 u46 46),Z7158,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3489⟩,⟨⟨(R u7 Z725 7),(R Z5141 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R Z6744 u108 108),Z1749,Z1749⟩,⟨(R u121 Z2547 121),Z7436,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z994 u28 28),(R Z5358 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1945 u46 46),Z6886,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7622,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4670 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5630,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7048,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3207 126),(R Z7828 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5020 u63 63) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5846 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2384 126),(R Z7211 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3534⟩,⟨⟨(R u12 Z771 12),(R Z5176 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1789 u43 43),Z6764,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z7467,Z2613,Z2613⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z5221 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,Z6805,Z1828,Z1828⟩,⟨Z2660,Z7504,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R Z5398 u90 90),Z1106,Z1106⟩,⟨Z1976,Z6919,Z1976,Z1976⟩,⟨(R u57 Z2943 57),(R Z7695 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4910 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,(R Z5689 u117 117),Z1374,Z1374⟩,⟨(R (R Z2186 u108 108) u122 122),Z7092,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3372⟩,⟨⟨Z682,(R (R Z5076 u84 84) u90 90),Z682,Z682⟩,⟨Z1655,(R Z6519 u108 108),Z1655,Z1655⟩,⟨(R Z2451 u127 127),Z7276,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z885,(R Z5273 u117 117),Z885,Z885⟩,⟨Z1851,Z6834,Z1851,Z1851⟩,⟨Z2686,(R Z7561 u108 108),Z2686,Z2686⟩⟩,⟨⟨Z294,Z4452,Z294,Z294⟩,⟨(R u7 Z1137 7),Z5454,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6975,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z7746 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4948 u90 90) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5731 u63 63) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z7124 u108 108),Z2253,Z2253⟩,Z3443⟩,⟨⟨Z703,(R Z5120 u84 84),Z703,Z703⟩,⟨Z1712,Z6732,Z1712,Z1712⟩,⟨Z2500,Z7390,Z2500,Z2500⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4123 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u87 87),(R Z5319 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1899,(R Z6865 u108 108),Z1899,Z1899⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7593 u28 28) u108 108),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4552 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1200 56),(R (R Z5502 u63 63) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2067,(R Z7032 u108 108),Z2067,Z2067⟩,⟨Z3115,Z7798,Z3115,Z3115⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4990 u63 63) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1546 126),(R Z5779 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2325,Z7164,Z2325,Z2325⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z5150 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z6749,Z1753,Z1753⟩,⟨(R u114 Z2590 114),Z7442,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3737⟩⟩,⟨⟨⟨Z164,(R Z4191 u90 90),Z164,Z164⟩,⟨(R Z1044 u29 29),(R Z5365 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1951,Z6890,Z1951,Z1951⟩,⟨(R u56 Z2884 56),(R Z7629 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4702,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5637 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7055,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7844 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨Z1635,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1635,Z1635⟩,⟨(R u126 Z2391 126),Z7227,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3568⟩,⟨⟨Z778,(R (R Z5188 u84 84) u117 117),Z778,Z778⟩,⟨(R u107 Z1796 107),Z6782,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2623,(R Z7479 u108 108),Z2623,Z2623⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5246 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z6810,Z1833,Z1833⟩,⟨Z2664,(R Z7512 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z269,(R (R (R Z4311 u63 63) u90 90) u127 127),Z269,Z269⟩,⟨Z1116,(R (R Z5413 u90 90) u117 117),Z1116,Z1116⟩,⟨(R u7 Z1986 7),Z6935,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7714 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4917 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5701 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u107 Z2228 107),Z7098,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3380⟩,⟨⟨Z687,(R (R Z5083 u84 84) u90 90),Z687,Z687⟩,⟨Z1659,Z6681,Z1659,Z1659⟩,⟨Z2463,(R Z7288 u108 108),Z2463,Z2463⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5288 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1860,(R Z6840 u28 28),Z1860,Z1860⟩,⟨Z2700,(R Z7568 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z298,Z4486,Z298,Z298⟩,⟨(R u7 Z1145 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6985,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R Z7754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4955,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1487 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2257 12),(R (R Z7133 u28 28) u108 108),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3449⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1736 u50 50),Z6736,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2504,(R Z7401 u28 28),Z2504,Z2504⟩,Z3689⟩⟩,⟨⟨⟨Z87,(R Z4131 u84 84),Z87,Z87⟩,⟨Z976,(R Z5325 u90 90),Z976,Z976⟩,⟨(R Z1921 u117 117),(R Z6874 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7605,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4587 u63 63) u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5593,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2077 u120 120),Z7039,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7808 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5001 u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5819 u117 117),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2342 u125 125),Z7172,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3510⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1757 114),Z6753,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2599 114),(R Z7448 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3750⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4234,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1054 93),(R Z5371 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1955,Z6894,Z1955,Z1955⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7639 u108 108),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4716 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5653,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z7072 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z7851 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R Z5056 u63 63) u127 127),Z652,Z652⟩,⟨Z1640,Z6001,Z1640,Z1640⟩,⟨Z2401,Z7243,Z2401,Z2401⟩,Z3577⟩,⟨⟨Z794,(R Z5196 u90 90),Z794,Z794⟩,⟨(R u107 Z1808 107),Z6788,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2640,(R Z7484 u108 108),Z2640,Z2640⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),(R Z5206 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1821,Z6794,Z1821,Z1821⟩,⟨Z2647,Z7494,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5380 u90 90),Z1082,Z1082⟩,⟨Z1966,Z6899,Z1966,Z1966⟩,⟨(R u57 Z2935 57),Z7672,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4729 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),Z5665,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2160,Z7081,Z2160,Z2160⟩,Z3328⟩,⟨⟨(R Z673 u30 30),(R Z5063 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1646,Z6151,Z1646,Z1646⟩,⟨(R u107 Z2428 107),(R Z7256 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z5257 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,Z6816,Z1838,Z1838⟩,⟨(R u56 Z2673 56),(R Z7518 u108 108),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z287,(R Z4354 u117 117),Z287,Z287⟩,⟨Z1124,Z5443,Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z6949 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7729 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z446,Z4926,Z446,Z446⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨(R u107 Z2235 107),(R Z7103 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3388⟩,⟨⟨Z693,(R Z5092 u84 84),Z693,Z693⟩,⟨(R u65 Z1692 65),Z6717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7322 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R (R Z5306 u63 63) u127 127),Z942,Z942⟩,⟨(R Z1868 u108 108),(R Z6847 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2741,(R Z7584 u108 108),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z316 7),Z4508,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1183,(R (R Z5472 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u56 Z2042 56),(R Z6995 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7761 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4962 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5752 u63 63) u127 127),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u12 Z2262 12),Z7147,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3458⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,Z6741,Z1743,Z1743⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7421,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z5353 u90 90),Z986,Z986⟩,⟨Z1928,Z6883,Z1928,Z1928⟩,⟨(R u56 Z2832 56),Z7613,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4656,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u120 120),Z7044,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),Z7824,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨Z1606,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2377 126),Z7201,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨Z768,(R (R (R Z5171 u63 63) u84 84) u127 127),Z768,Z768⟩,⟨Z1771,Z6759,Z1771,Z1771⟩,⟨(R (R u114 Z2610 114) u122 122),Z7463,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),Z5215,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1825,Z6800,Z1825,Z1825⟩,⟨Z2655,Z7500,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5393 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1973,Z6906,Z1973,Z1973⟩,⟨(R u57 Z2940 57),(R Z7692 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4905 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5685,Z1370,Z1370⟩,⟨Z2180,Z7086,Z2180,Z2180⟩,Z3352⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5071 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1652,(R Z6493 u28 28),Z1652,Z1652⟩,⟨(R u107 Z2434 107),Z7273,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z5266,Z859,Z859⟩,⟨Z1847,(R Z6829 u28 28),Z1847,Z1847⟩,⟨(R u56 Z2683 56),(R (R Z7527 u28 28) u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨Z291,(R (R Z4367 u63 63) u127 127),Z291,Z291⟩,⟨Z1128,(R Z5450 u117 117),Z1128,Z1128⟩,⟨(R u71 Z2010 71),Z6957,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z459,(R Z4940 u90 90),Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),Z5727,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7107,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3433⟩,⟨⟨Z700,(R (R Z5098 u84 84) u117 117),Z700,Z700⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R (R Z7358 u28 28) u108 108),Z2489,Z2489⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4107 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5315 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1879,(R Z6859 u108 108),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7590 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4539 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1195 56),(R Z5490 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2057,(R Z7012 u108 108),Z2057,Z2057⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7766 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),Z4986,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5770 u117 117),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2318 u46 46),(R Z7159 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3491⟩,⟨⟨(R u71 Z733 71),(R (R Z5144 u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1750 114),Z6745,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u121 Z2548 121),Z7437,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z995 u28 28),(R (R Z5359 u90 90) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1948 u46 46),Z6887,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7623 u108 108),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4671 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z7049 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),(R Z7833 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5035 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5848 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z7216,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨Z773,(R (R (R Z5177 u63 63) u84 84) u127 127),Z773,Z773⟩,⟨(R Z1790 u43 43),Z6768,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2614,(R Z7470 u108 108),Z2614,Z2614⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z5235,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6806,Z1829,Z1829⟩,⟨Z2661,Z7505,Z2661,Z2661⟩⟩,⟨⟨Z247,(R Z4308 u90 90),Z247,Z247⟩,⟨Z1108,(R Z5401 u90 90),Z1108,Z1108⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R Z7696 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4911 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5691,Z1375,Z1375⟩,⟨(R Z2187 u122 122),Z7094,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3373⟩,⟨⟨Z683,(R (R Z5077 u84 84) u90 90),Z683,Z683⟩,⟨Z1656,(R Z6551 u28 28),Z1656,Z1656⟩,⟨Z2454,(R Z7279 u108 108),Z2454,Z2454⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u50 50),Z5275,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1854,(R Z6835 u108 108),Z1854,Z1854⟩,⟨(R Z2690 u50 50),(R Z7562 u108 108),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z295,(R (R Z4466 u63 63) u127 127),Z295,Z295⟩,⟨(R u7 Z1139 7),Z5457,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z6978 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7749 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4950 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1475 93),Z5733,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2254,Z7126,Z2254,Z2254⟩,Z3445⟩,⟨⟨Z704,(R Z5122 u84 84),Z704,Z704⟩,⟨Z1723,Z6733,Z1723,Z1723⟩,⟨(R Z2501 u108 108),Z7391,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4125 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z971,(R Z5320 u90 90),Z971,Z971⟩,⟨Z1902,Z6867,Z1902,Z1902⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7594 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4562,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1201 56),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2069,(R Z7033 u108 108),Z2069,Z2069⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7799 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z553 12),Z4991,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1553,(R (R Z5782 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2328,(R Z7167 u108 108),Z2328,Z2328⟩,Z3503⟩,⟨⟨(R u71 Z742 71),(R Z5152 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1754 114),Z6750,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2592 114),Z7443,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3738⟩⟩,⟨⟨⟨Z180,Z4194,Z180,Z180⟩,⟨Z1046,(R Z5366 u90 90),Z1046,Z1046⟩,⟨Z1952,(R Z6891 u28 28),Z1952,Z1952⟩,⟨(R u56 Z2885 56),Z7632,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4704,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5646 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7066,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3303 126),(R Z7845 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z5041 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1637,(R (R Z5868 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u126 Z2393 126),(R Z7234 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3569⟩,⟨⟨Z782,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z782,Z782⟩,⟨Z1797,(R Z6783 u28 28),Z1797,Z1797⟩,⟨Z2632,Z7481,Z2632,Z2632⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z5247,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z6811,Z1834,Z1834⟩,⟨Z2665,Z7513,Z2665,Z2665⟩⟩,⟨⟨Z270,(R (R (R Z4312 u63 63) u90 90) u127 127),Z270,Z270⟩,⟨Z1118,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z6936 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z7715,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4919 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5703 u117 117),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z7099,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3382⟩,⟨⟨Z689,(R (R Z5086 u84 84) u90 90),Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z6699 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z7289 u108 108),Z2472,Z2472⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z5291 u63 63) u127 127),Z917,Z917⟩,⟨Z1863,(R Z6841 u28 28),Z1863,Z1863⟩,⟨(R u114 Z2706 114),Z7571,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z309 7),Z4488,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5466,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6988 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7755 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4956,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z5743 u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2258 12),(R Z7135 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3451⟩,⟨⟨(R u7 Z713 7),(R Z5127 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1737 u50 50),Z6737,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R Z2505 u108 108),(R Z7407 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3690⟩⟩,⟨⟨⟨Z88,(R Z4138 u84 84),Z88,Z88⟩,⟨Z977,(R (R (R Z5326 u63 63) u90 90) u127 127),Z977,Z977⟩,⟨(R Z1922 u117 117),Z6876,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2818 126),Z7607,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,(R (R Z4645 u63 63) u127 127),Z334,Z334⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5594 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2078,Z7040,Z2078,Z2078⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7809,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),Z5005,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u93 Z1580 93),Z5821,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2344 u125 125),Z7191,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3512⟩,⟨⟨(R u71 Z749 71),(R Z5165 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1758 114),(R Z6754 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2602 114),(R (R Z7449 u28 28) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4236,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1957,Z6895,Z1957,Z1957⟩,⟨(R (R u56 Z2900 56) u64 64),Z7641,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5658,Z1341,Z1341⟩,⟨Z2136,Z7077,Z2136,Z2136⟩,Z3319⟩,⟨⟨Z653,(R (R Z5057 u84 84) u90 90),Z653,Z653⟩,⟨Z1641,Z6081,Z1641,Z1641⟩,⟨(R Z2423 u43 43),(R Z7244 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3610⟩,⟨⟨Z798,(R Z5197 u90 90),Z798,Z798⟩,⟨Z1814,(R Z6789 u108 108),Z1814,Z1814⟩,⟨Z2642,(R Z7485 u108 108),Z2642,Z2642⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30684 ok30684)
