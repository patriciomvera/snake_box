import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31282 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112162668757003) (lf 57349) (lf 57349)) (node (lf 125905692565667) (lf 1117012562409111606) (lf 125905692565667) (lf 125905692565667)) (node (lf 990906280989720716) (lf 1130500274633703462) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16645021926) (lf 1044936278955327514) (lf 16645021926) (lf 16645021926))) (node (node (lf 95118293049477) (lf 112160655458332) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 126456722931776) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 1130517868967493702) (lf 66526963769431) (lf 66526963769431)) (node (lf 3457297) (lf 7305766428382346068006) (lf 3457297) (lf 3457297))) (node (node (lf 46732801187861) (lf 864793394579767354) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935583406) (lf 15435874388) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025212113) (lf 7674593209172499939340) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 972886383511928902) (lf 3162439) (lf 3162439))) (node (node (lf 6936696433977169445004) (lf 136353133035572) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821732469624815622) (lf 1130531059751780372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 7969849205141493235732) (lf 136904835915977) (lf 136904835915977)) (lf 3383707))) (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 3288653861) (lf 8486367067296275890234) (lf 3288653861) (lf 3288653861)) (node (lf 13893198023) (lf 1130514568553513002) (lf 13893198023) (lf 13893198023)) (node (lf 9445854496202495295672) (lf 882806692772347936) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 81605370723245044590002182) (lf 8265006121918684200988) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 125357748043848) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1103509466014089296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 1071957877793341482) (lf 3293467) (lf 3293467))) (node (node (lf 1515671) (lf 123158993928288) (lf 1515671) (lf 1515671)) (node (lf 106115288670369) (lf 16643981398) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 7969876222341210996748) (lf 6913024035) (lf 6913024035)) (node (lf 3244369) (lf 1071984267011932264) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 126459138850868) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 1103503964563554326) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407076245678) (lf 828750302432985110) (lf 131407076245678) (lf 131407076245678)) (lf 1008892084880637959))) (node (node (node (lf 1220741) (lf 136348770959444) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 119859250413626) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 1130534360165761072) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014640521278) (lf 8191237162221244547104) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 3288604689) (lf 10469670940) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814629402) (lf 136353133035604) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 6272559594774731063308) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 1044936280431722544) (lf 3457321) (lf 3457321))) (node (node (lf 85232590831888008332066826) (lf 125359359361120) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235326147) (lf 16644866168) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 7969687075554907602964) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 8781650082664010203198) (lf 3440987) (lf 3440987))) (node (node (lf 10625756967207516225564) (lf 112163071459382) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 128107668906181) (lf 1130531060154433562) (lf 128107668906181) (lf 128107668906181)) (node (lf 811059) (lf 1044936278686892054) (lf 811059) (lf 811059)) (lf 119858310889483))) (node (node (node (lf 221195) (lf 1117019160754192486) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 12885590080) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522516036) (lf 1130514569895690302) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3449251) (lf 972878685588357156) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 119852807929940) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373646) (lf 6125012663782550487052) (lf 123160269373646) (lf 123160269373646)) (node (lf 3506491) (lf 8781623053369664536624) (lf 3506491) (lf 3506491))) (node (node (lf 1286173) (lf 12482723892) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 1130534357749841932) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870068535266394310) (lf 7969741118750436147220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457393) (lf 8560262136579375169606) (lf 3457393) (lf 3457393))) (node (node (lf 1335331) (lf 123158993305654) (lf 1335331) (lf 1335331)) (node (lf 927853687049044106) (lf 1103503965234642976) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 8560262110191096102934) (lf 1728691) (lf 1728691)) (lf 15301246987)))) (node (node (node (node (lf 155655) (lf 1008908577555300359) (lf 155655) (lf 155655)) (node (lf 125355399856260) (lf 1117015860944044086) (lf 125355399856260) (lf 125355399856260)) (node (lf 6376005711) (lf 1130512369261789222) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 7674584212968361459744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6346382602072256233604) (lf 1008892084880850972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532529) (lf 1035940077903855688) (lf 532529) (lf 532529)) (node (lf 66526426865737) (lf 1130525565549002822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 7969885243834116915238) (lf 3277077) (lf 3277077))) (node (node (lf 10537312389) (lf 900825490133680192) (lf 10537312389) (lf 10537312389)) (node (lf 105015844126878) (lf 125358956036182) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025113761) (lf 7305703363693911605260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293511) (lf 999910180299456586) (lf 3293511) (lf 3293511))) (node (node (lf 8117414155484147122316) (lf 688180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113263121064130) (lf 1130493676490096662) (lf 113263121064130) (lf 113263121064130)) (node (lf 1117020816129425608) (lf 7969876226739257507860) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539327))) (node (node (node (lf 1335443) (lf 1008916274136809483) (lf 1335443) (lf 1335443)) (node (lf 162734700544036) (lf 109963645616186) (lf 162734700544036) (lf 162734700544036)) (node (lf 16040714439) (lf 1130531061228175402) (lf 16040714439) (lf 16040714439)) (node (lf 2056413) (lf 972878685319921696) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 918844285615931420) (lf 1695889) (lf 1695889)) (node (lf 169328347856916) (lf 119860189937736) (lf 169328347856916) (lf 169328347856916)) (node (lf 12765570287405265141786) (lf 1103509466550960216) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 8560226092389193351210) (lf 3440925) (lf 3440925))) (node (node (lf 14563942549) (lf 11543429204) (lf 14563942549) (lf 14563942549)) (node (lf 9445602264933595545776) (lf 15302606938) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 8781695091172493295628) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 7674737351848366751806) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 16643981364) (lf 14966595743) (lf 14966595743)) (node (lf 12101532535098593321030) (lf 1130534358420930582) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 909361) (lf 7305658333195195957270) (lf 909361) (lf 909361)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 1138774) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 15302344762) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 134703463465030) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303889002688) (lf 7969930276531855818784) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187981) (lf 125354795253788) (lf 1187981) (lf 1187981)) (node (lf 105015911276699) (lf 1671254) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832738461) (lf 7231790286609372577804) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 8781505959779352690736) (lf 3326251) (lf 3326251))) (node (node (lf 120407194837147) (lf 1867948) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1130485979237498892) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7010483405318030360596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 1008911876090232886) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638077641) (lf 1130496975696117792) (lf 15638077641) (lf 15638077641)) (node (lf 2056437) (lf 8191210135125922136086) (lf 2056437) (lf 2056437)) (lf 15302230027))) (node (node (node (lf 1269899) (lf 94568469659676) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 12885606464) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522401300) (lf 1103503967247908926) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 828755801064947750) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 704596) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269275294) (lf 7305604284502109274124) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375425) (lf 936853188446388286) (lf 3375425) (lf 3375425))) (node (node (lf 18143888187405) (lf 1035933474257109044) (lf 18143888187405) (lf 18143888187405)) (node (lf 918844288368394372) (lf 1103473178103300116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266164902) (lf 7305703368091958116372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3252619) (lf 8781695123058330501190) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 5772050486) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 1130534359092019232) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 6272613645666841002010) (lf 2023543) (lf 2023543)) (lf 136348770959412)))) (node (node (node (node (lf 548875) (lf 12482723847) (lf 548875) (lf 548875)) (node (lf 6912663591) (lf 16643981366) (lf 6912663591) (lf 6912663591)) (node (lf 7449731147) (lf 1103503965637296166) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456441) (lf 7674593220167616217120) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 139271) (lf 7084387479601361141788) (lf 139271) (lf 139271)) (node (lf 864788446912544912) (lf 981894675970031688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987481672) (lf 1130517869235929162) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927))) (node (node (lf 10256777031044682629126) (lf 1008911881190768704) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028256) (lf 1035951066443415638) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191888) (lf 855785093665898508) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162443) (lf 999913478834339920) (lf 3162443) (lf 3162443))) (node (node (lf 2214846487) (lf 126450683002932) (lf 2214846487) (lf 2214846487)) (node (lf 126457663250626) (lf 134702523662358) (lf 126457663250626) (lf 126457663250626)) (node (lf 909415) (lf 7969930269934786052116) (lf 909415) (lf 909415)) (lf 85771235541020))) (node (node (node (lf 1089541) (lf 119860458774618) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 1035930175722389562) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223439) (lf 1130507971886301232) (lf 6510223439) (lf 6510223439)) (node (lf 2105533) (lf 7305766425083811184672) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 981896879422521372) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578662) (lf 1035953272043389000) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 1130534363252768862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 8781650071668893925418) (lf 3211553) (lf 3211553))) (node (node (lf 1515681) (lf 136350985551956) (lf 1515681) (lf 1515681)) (node (lf 9445602263833815416992) (lf 1035953273654001760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 7674521155976508391444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424599) (lf 8781541996272953114686) (lf 3424599) (lf 3424599))) (node (node (lf 12819095703) (lf 102260353220662) (lf 12819095703) (lf 12819095703)) (node (lf 13490512069) (lf 1130496975293464602) (lf 13490512069) (lf 13490512069)) (node (lf 860241) (lf 7969786155846221561878) (lf 860241) (lf 860241)) (lf 11543166987))) (node (node (node (lf 13221798021) (lf 14630469643) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 8486403099391829803072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 134704671424600) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 8560289137286418513952) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 8265123215508996046876) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029082) (lf 1035951073288568928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338135) (lf 7969660049559096819724) (lf 6510338135) (lf 6510338135)) (node (lf 3506485) (lf 8560181059691454447664) (lf 3506485) (lf 3506485))) (node (node (lf 102815008776339) (lf 102258474139700) (lf 102815008776339) (lf 102815008776339)) (node (lf 11953868501719538221060) (lf 1130496974353940492) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 131407277777095) (lf 8191075026037589147668) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490145) (lf 8191327254005001420868) (lf 3490145) (lf 3490145))) (node (node (lf 12953329821) (lf 1116998268757737526) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 1103489671583268896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 7674737329858134196246) (lf 2056439) (lf 2056439)) (lf 9328574516))) (node (node (node (lf 9887580933094851559428) (lf 125355869569052) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702695) (lf 8486484164185122619456) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 1103490773510832196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 102266124582966) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 14630469716) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018337) (lf 6272613637970259607564) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 1071961177267748926) (lf 3506497) (lf 3506497))) (node (node (lf 88521223397517) (lf 1035937872303685684) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 855785094202769428) (lf 7047274569) (lf 7047274569)) (node (lf 3449251) (lf 8560262142076933308496) (lf 3449251) (lf 3449251))) (node (node (lf 11476983971) (lf 119852807929910) (lf 11476983971) (lf 11476983971)) (node (lf 121509793849485) (lf 138001058660388) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 7674566195271317061658) (lf 8121147447) (lf 8121147447)) (lf 15301959734)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825483422728203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 864793388808405050) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448523) (lf 1130500274902138922) (lf 14027448523) (lf 14027448523)) (node (lf 9445854497302812360920) (lf 7674638256163890004000) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 385035) (lf 102265050841116) (lf 385035) (lf 385035)) (node (lf 105564995944592) (lf 13422461000) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711885001) (lf 1130534361910591562) (lf 16711885001) (lf 16711885001)) (node (lf 3162395) (lf 8781695105466144456742) (lf 3162395) (lf 3162395))) (node (node (lf 10805764245) (lf 109962706190408) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 1867862) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397715736690848) (lf 7674701295563557027852) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293515) (lf 1044953873154637912) (lf 3293515) (lf 3293515))) (node (node (lf 4228112411) (lf 1035947767908483124) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1130512368188047382) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040902862) (lf 8781650059574266019860) (lf 16040902862) (lf 16040902862)) (lf 85767678558219))) (node (node (node (lf 2483200005) (lf 5772050443) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 125356808519738) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573325) (lf 1103500667773452336) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058959936684220) (lf 8560145022098342395936) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1187857) (lf 85767679016988) (lf 1187857) (lf 1187857)) (node (lf 16644571321) (lf 136352864600136) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029609626) (lf 5682263784414951669772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 909828291610361904) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 125358956707930) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 9150621011627589025888) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 828747003763834900) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227993) (lf 8191327250706466537534) (lf 3227993) (lf 3227993))) (node (node (lf 1318945) (lf 1035930175722176566) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1130512368456482842) (lf 14564270279) (lf 14564270279)) (node (lf 1657385142991847472) (lf 891813891356016662) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 105564660129856))) (node (node (node (lf 1646737) (lf 1117015860944044043) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 1008918479602712640) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 134706147819630) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 855785095276511268) (lf 3285391) (lf 3285391))) (node (node (lf 14027071633) (lf 9150566931048665137180) (lf 14027071633) (lf 14027071633)) (node (lf 12953559227) (lf 1867980) (lf 12953559227) (lf 12953559227)) (node (lf 6376054863) (lf 5682272791614206427148) (lf 6376054863) (lf 6376054863)) (node (lf 3424567) (lf 8560226095687728234544) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 15301263412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459212463588810756) (lf 1130514566540247052) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 128108608413863) (lf 7969732111551181389844) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408231) (lf 7969930297422576746566) (lf 3408231) (lf 3408231))) (node (node (lf 123708011454621) (lf 13422362678) (lf 123708011454621) (lf 123708011454621)) (node (lf 113813212455107) (lf 1103496268653133856) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 8560199059796312801302) (lf 2056419) (lf 2056419)) (lf 13690634251))) (node (node (node (lf 1206980094170578948) (lf 981870486713958428) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819226795) (lf 8486511185782886891584) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 1130525565414785092) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 972878685722574886) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 11543429174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 1117015860944044116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315872) (lf 7674566187574735667212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195205) (lf 999906881764573252) (lf 3195205) (lf 3195205))) (node (node (lf 103914386186381) (lf 119860458373172) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687899719) (lf 1130517865612050452) (lf 56630687899719) (lf 56630687899719)) (node (lf 860233) (lf 1044936278552674324) (lf 860233) (lf 860233)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075))) (node (node (lf 8338730055520019054755) (lf 1008926169741606966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990906280989769924) (lf 1103503965503078436) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798679) (lf 8781415875692177211418) (lf 7986798679) (lf 7986798679)) (lf 1138742))))) (node (node (node (node (node (lf 155653) (lf 102260219002891) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 125359358738486) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7969930273233320935450) (lf 2039929) (lf 2039929))) (node (node (lf 112710479093893) (lf 85767544553500) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1103500669249847366) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178773) (lf 8191210143922015158310) (lf 3178773) (lf 3178773))) (node (node (lf 46732801122309) (lf 102266124795962) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565935583390) (lf 1117019159478976596) (lf 105565935583390) (lf 105565935583390)) (node (lf 123710025212065) (lf 7969741114352389636108) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211591) (lf 999907981276201030) (lf 3211591) (lf 3211591))) (node (node (lf 8117288054694580748428) (lf 5772050484) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98531217821735768226848774) (lf 1130534358286712852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 8560145015501272629268) (lf 136904835899593) (lf 136904835899593)) (lf 3408255))) (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 7046750245) (lf 105565599039546) (lf 7046750245) (lf 7046750245)) (node (lf 14966972619) (lf 1130517867088445482) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 891813892027105312) (lf 2056411) (lf 2056411))) (node (node (lf 1187979) (lf 1026926278626246684) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 13422477384) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 1130534362313244752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326235) (lf 8560181056392919564330) (lf 3326235) (lf 3326235))) (node (node (lf 1777815) (lf 15302492332) (lf 1777815) (lf 1777815)) (node (lf 141300197695665) (lf 1026943874973302874) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 7674737324360576057356) (lf 15504023779) (lf 15504023779)) (node (lf 3260753) (lf 7305793463174249873470) (lf 3260753) (lf 3260753))) (node (node (lf 10805829787) (lf 1867828) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874309) (lf 1130525562327777302) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 7969714098252183502870) (lf 131407076245678) (lf 131407076245678)) (lf 125354794778635))) (node (node (node (lf 1351813) (lf 119852807929867) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 9150566947541339553850) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322191048) (lf 134702926594110) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17249018081) (lf 7674737335355692335136) (lf 17249018081) (lf 17249018081))) (node (node (lf 5436088337) (lf 1116978477548601372) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814563866) (lf 119860458373206) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 6493920523659648335884) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 1071957878195994672) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 1035951071141085280) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 136354877866086) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 8559982885914686996500) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539291) (lf 8781695118660283990078) (lf 3539291) (lf 3539291))) (node (node (lf 10625756967207516225552) (lf 105558753935414) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564270277) (lf 1130534358689366042) (lf 14564270277) (lf 14564270277)) (node (lf 679987) (lf 1071957876451164182) (lf 679987) (lf 679987)) (lf 119858311290970))) (node (node (node (lf 352267) (lf 16643981323) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 981890277923536960) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522515988) (lf 1130517868430622782) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3482023) (lf 1044936279626416164) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 15302098972) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 123151745466452) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 6272586616372495335436) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 8781695110963702595632) (lf 3522875) (lf 3522875))) (node (node (lf 18143888236565) (lf 900825483422728244) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 1130488178797658132) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394278) (lf 7674611227969055965204) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3482023) (lf 8781623065464292442182) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 15302492214) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300426) (lf 1130525562998865952) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 8781623039076013375510) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 425991)))) (node (node (node (node (lf 548871) (lf 125356808290315) (lf 548871) (lf 548871)) (node (lf 125355869642884) (lf 126459138850870) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 1130514568285077542) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 7969732118148251156512) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7526974222789667537028) (lf 125354794991644) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 13691846728) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769417) (lf 1103509465343000646) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326229) (lf 8191246172719034187814) (lf 3326229) (lf 3326229))) (node (node (lf 85771907383428) (lf 112163072344128) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 14630469718) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 7674638245168773726220) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342663) (lf 1044946176573243466) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615890572) (lf 119852807929908) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035941177416278210) (lf 1130494776001740822) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136355080093896) (lf 7674737328758622568468) (lf 136355080093896) (lf 136355080093896)) (lf 85771235328007))) (node (node (node (lf 1597587) (lf 13690896395) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 981896881435787322) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1130534359763107882) (lf 16040845519) (lf 16040845519)) (node (lf 2056381) (lf 999900283084193824) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 900805693018800156) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 8486511190180933402696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 1103512765085892696) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 8781587021274110623786) (lf 3490077) (lf 3490077))) (node (node (lf 1515669) (lf 119858310889556) (lf 1515669) (lf 1515669)) (node (lf 9445602264933595545760) (lf 1117018066544164954) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007331) (lf 5682272796012252938260) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 7969885257028256448574) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 900822184887795766) (lf 10671579287) (lf 10671579287)) (node (lf 12101532535098593321028) (lf 1130491477735243802) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7449944145) (lf 7674593214670058078230) (lf 7449944145) (lf 7449944145)) (lf 1116978477548142603))) (node (node (node (lf 13221601413) (lf 136347495612427) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 126456320278586) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 138002266783818) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 8560226086891635212320) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 1035913683047989276) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 14631403610) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 7969876242132420296752) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 136354744074360) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1130488178260787212) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 7305631310497920057364) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342687) (lf 7969930296323065118788) (lf 3342687) (lf 3342687))) (node (node (lf 12953329823) (lf 125357210992694) (lf 12953329823) (lf 12953329823)) (node (lf 15638143177) (lf 1130500274231050272) (lf 15638143177) (lf 15638143177)) (node (lf 2007267) (lf 8560145016600784257046) (lf 2007267) (lf 2007267)) (lf 126455381057638))) (node (node (node (lf 1400971) (lf 94568469676060) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1116998268757917760) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1130525565012131902) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 109962706092084) (lf 12013707411) (lf 12013707411)) (node (lf 4362592315) (lf 136347495612500) (lf 4362592315) (lf 4362592315)) (node (lf 122610177917086) (lf 7674539165976971395084) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 972881985465417790) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305635340) (lf 12885426228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026930679425286276) (lf 1130494775867523092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 7674638249566820237332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 8781587038866296668234) (lf 3375481) (lf 3375481))) (node (node (lf 11476967587) (lf 15301509174) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1130494776941264932) (lf 114912724082829) (lf 114912724082829)) (node (lf 991351) (lf 828750302701420570) (lf 991351) (lf 991351)) (lf 105562444922934)))) (node (node (node (node (lf 286739) (lf 12482723851) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 7379562422871689527354) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989319) (lf 1130525563401519142) (lf 6375989319) (lf 6375989319)) (node (lf 141303956185305) (lf 7969741125347505913888) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 253969) (lf 918836589034422300) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 1008916274136907848) (lf 105564995961004) (lf 105564995961004)) (node (lf 136904298930377) (lf 1103503968053215306) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277079) (lf 8781623047872106397734) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044239291965446) (lf 125357211877440) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1441187619047604256) (lf 15033172054) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8302034753247350751392) (lf 936849886958714892) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195211) (lf 1044949475108126800) (lf 3195211) (lf 3195211))) (node (node (lf 4228128799) (lf 704564) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1130507970141470742) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 8191291198819703324692) (lf 7449927727) (lf 7449927727)) (lf 864776894657298443))) (node (node (node (lf 1409392645) (lf 123158993305611) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 12482936890) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223433) (lf 1103489672657010736) (lf 6510223433) (lf 6510223433)) (node (lf 2007261) (lf 7674701306558673305632) (lf 2007261) (lf 2007261))) (node (node (lf 1695903) (lf 1035940074951065628) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 15302459464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 1103512766159634536) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244321) (lf 855785096081817648) (lf 3244321) (lf 3244321))) (node (node (lf 1777825) (lf 15302230102) (lf 1777825) (lf 1777825)) (node (lf 1597507) (lf 15302656096) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 7969669061156398088212) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490135) (lf 7969930293024530235454) (lf 3490135) (lf 3490135))) (node (node (lf 14966579351) (lf 981886979388424246) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035271) (lf 1130500273828397082) (lf 128107132035271) (lf 128107132035271)) (node (lf 860209) (lf 8560081966206000955414) (lf 860209) (lf 860209)) (lf 11543863350))) (node (node (node (lf 188423) (lf 1117012562409111563) (lf 188423) (lf 188423)) (node (lf 846773498580123788) (lf 109964048269376) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6107619411) (lf 134705074077790) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 8781695102167609573408) (lf 3227907) (lf 3227907))) (node (node (lf 1450129) (lf 1026940572277620764) (lf 1450129) (lf 1450129)) (node (lf 9224227824150619963546) (lf 15034056800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338127) (lf 8191020978444014092300) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 8781541988576371720240) (lf 3522869) (lf 3522869))) (node (node (lf 120409073901723) (lf 105557411676212) (lf 120409073901723) (lf 120409073901723)) (node (lf 1459205866317692932) (lf 1130500272888872972) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777063) (lf 8560009907512451268628) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 8560262135479863541828) (lf 3514795) (lf 3514795))) (node (node (lf 15100813469) (lf 109956800512054) (lf 15100813469) (lf 15100813469)) (node (lf 1486230763019452426) (lf 1130511269347491872) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023651) (lf 7969885235038023893014) (lf 2023651) (lf 2023651)) (lf 105557411659787))) (node (node (node (lf 9887580933094851559428) (lf 1035922482765021212) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819243183) (lf 119859653066816) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 1103496271069052996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 891813892429758502) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 105564659515446) (lf 14161207443) (lf 14161207443)) (node (lf 4228341815) (lf 1117012562409111636) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 828750301761896460) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 891820490707484740) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638235) (lf 13422362676) (lf 103914654638235) (lf 103914654638235)) (node (lf 43435608825923) (lf 138001058529300) (lf 43435608825923) (lf 43435608825923)) (node (lf 860263) (lf 891813891221798932) (lf 860263) (lf 860263)) (node (lf 3473785) (lf 8781623070961850581072) (lf 3473785) (lf 3473785))) (node (node (lf 12013854883) (lf 123151745466422) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 1130507971080994852) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 7969714100451206758426) (lf 974951) (lf 974951)) (lf 126453166161974)))) (node (node (node (node (lf 1138821) (lf 105558753935371) (lf 1138821) (lf 1138821)) (node (lf 15436406946) (lf 8043645209526441345082) (lf 15436406946) (lf 15436406946)) (node (lf 14027448519) (lf 138001058709546) (lf 14027448519) (lf 14027448519)) (node (lf 9445854497302812360888) (lf 7969786161343779700768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 385031) (lf 7379562406379015110684) (lf 385031) (lf 385031)) (node (lf 3691421747) (lf 1117002666804412488) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007624) (lf 1103500669920936016) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 828759099868315690) (lf 3195163) (lf 3195163))) (node (node (lf 1237141) (lf 1008916279237279816) (lf 1237141) (lf 1237141)) (node (lf 141300197744825) (lf 136354743648342) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746396616225063072) (lf 7969849200743446724620) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3342667) (lf 1071975470918910040) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 14630469684) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 1130514567211335702) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902830) (lf 8781695095570539806740) (lf 16040902830) (lf 16040902830)) (lf 85771235803164))) (node (node (node (lf 4630683653) (lf 119852807913483) (lf 4630683653) (lf 4630683653)) (node (lf 837765199746654346) (lf 12482953274) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085573321) (lf 1130522265537675312) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449862207) (lf 7305793446681575456800) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731789) (lf 1008892084881096732) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 15302492244) (lf 1531963) (lf 1531963)) (node (lf 9224362949183415074970) (lf 5903624713299868942348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 936849889374634032) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 1035947772606201946) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 136354475212896) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 7010456383720266088468) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277145) (lf 8560262132181328658494) (lf 3277145) (lf 3277145))) (node (node (lf 53330676293661) (lf 12482723894) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012103) (lf 1130514567479771162) (lf 15638012103) (lf 15638012103)) (node (lf 974931) (lf 936849887629803542) (lf 974931) (lf 974931)) (lf 109962706092039))) (node (node (node (lf 13422952580) (lf 1867787) (lf 13422952580) (lf 13422952580)) (node (lf 3288719403) (lf 125358017347648) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 138004682702958) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 882806693040783396) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 1026943870812553244) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 136354744336504) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 7305586270103599759372) (lf 6376054815) (lf 6376054815)) (node (lf 3359035) (lf 8781587024572645507120) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 126450682740788) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907571876035) (lf 1130517865075179532) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 828753600833699860) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 8560226107782356140102) (lf 3424615) (lf 3424615))) (node (node (lf 15100813457) (lf 13690896438) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 1130517866417356832) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 7969930271034297679894) (lf 2056403) (lf 2056403)) (lf 5637570571))) (node (node (node (lf 95118293082253) (lf 10469408796) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1103509465208782916) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 119858310889526) (lf 1220629) (lf 1220629)) (node (lf 106115691405487) (lf 126459138850900) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457250336) (lf 7969714092754625363980) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227973) (lf 1044942878038360132) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230797) (lf 15302492212) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687883331) (lf 1103500665894404116) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032777) (lf 1071957876316946452) (lf 8121032777) (lf 8121032777)) (node (lf 3219847) (lf 8560289168072744091736) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 125358956036150) (lf 1351717) (lf 1351717)) (node (lf 936861435992506508) (lf 1130525563267301412) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 7969786158045244817434) (lf 7986798647) (lf 7986798647)) (lf 136348770959414))))) (node (node (node (node (node (lf 286725) (lf 102260353220619) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 1035951066443415606) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 138001058676774) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264484952) (lf 8781650062872800903194) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 112711552835717) (lf 85767678771228) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477615) (lf 112163608494152) (lf 4362477615) (lf 4362477615)) (node (lf 53332287332425) (lf 1130522267014070342) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195157) (lf 8560145025396877279270) (lf 3195157) (lf 3195157))) (node (node (lf 10182981046450943836164) (lf 981886984891613242) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144299262110) (lf 16643981396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025179345) (lf 828759097855049740) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227975) (lf 1044943977549987910) (lf 3227975) (lf 3227975))) (node (node (lf 8117414157133615939732) (lf 15301509172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 98531217821735768159698950) (lf 1130488178931875862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 7305793440084505690132) (lf 136355080093924) (lf 136355080093924)) (lf 3441023))) (node (node (node (lf 1335435) (lf 112163608395783) (lf 1335435) (lf 1335435)) (node (lf 7046832167) (lf 9150449853951027707962) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 1130522265135022122) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 909828290536620064) (lf 2056379) (lf 2056379))) (node (node (lf 1302673) (lf 8486367050803601473564) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 1117002666804428872) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 1103503968992739416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 8781541985277836836906) (lf 3375389) (lf 3375389))) (node (node (lf 1319061) (lf 126457528811622) (lf 1319061) (lf 1319061)) (node (lf 141300197695649) (lf 123159932829786) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 7969885229540465754124) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 7674728344649111994430) (lf 3342673) (lf 3342673))) (node (node (lf 10805829783) (lf 136354743648308) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745221) (lf 1103509462121775126) (lf 57730333745221) (lf 57730333745221)) (node (lf 909417) (lf 8560009908611962896406) (lf 909417) (lf 909417)) (lf 125354795687964))) (node (node (node (lf 1613957) (lf 123151745466379) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 1026943872825819194) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 138001461477438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018049) (lf 7969885240535582031904) (lf 17249018049) (lf 17249018049))) (node (node (lf 5436219409) (lf 981870486714236956) (lf 5436219409) (lf 5436219409)) (node (lf 1414162721943142426) (lf 123158993305686) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305037) (lf 828743704692031500) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7969849220534656024624) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 15033794656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1103463281961631756) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 6272613642368306118676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211615) (lf 7674737355146901635140) (lf 3211615) (lf 3211615))) (node (node (lf 10625756967207516209168) (lf 105558888153142) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15638012101) (lf 1130493677161185312) (lf 15638012101) (lf 15638012101)) (node (lf 1666396739890462770) (lf 7305766419586253045782) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123156845821963))) (node (node (node (lf 614411) (lf 16644137080) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 1008911876090413120) (lf 4228243499) (lf 4228243499)) (node (lf 12544182333624451366932) (lf 1103500668712976446) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3514795) (lf 8560145024297365651492) (lf 3514795) (lf 3514795))) (node (node (lf 5570224147) (lf 1117018062383415324) (lf 5570224147) (lf 5570224147)) (node (lf 864795044787617948) (lf 15301525588) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123160269373598) (lf 828747003226963980) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244351) (lf 882809992917844030) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236557) (lf 981890277923356724) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 1130491477332590612) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 8191120062033862934548) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391859) (lf 8560289158177139441734) (lf 3391859) (lf 3391859))) (node (node (lf 2885984291) (lf 126457528238134) (lf 2885984291) (lf 2885984291)) (node (lf 981896882577490058) (lf 1103509462792863776) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 8781695096670051434518) (lf 2040053) (lf 2040053)) (lf 1138740)))) (node (node (node (node (lf 155659) (lf 125356808953914) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1867830) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1130517866820010022) (lf 5302214727) (lf 5302214727)) (node (lf 141303956300009) (lf 828753601639006240) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7527046280383705464964) (lf 1035913683047727132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 1117004871196672072) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691792317210438565960) (lf 1130531063107223622) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162391) (lf 8781541983078813581350) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 105564659695680) (lf 1237015) (lf 1237015)) (node (lf 35738356162593) (lf 1117012562409111638) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 7969786150348663422988) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424585) (lf 1071967774337515594) (lf 3424585) (lf 3424585))) (node (node (lf 1302559) (lf 123151745466420) (lf 1302559) (lf 1302559)) (node (lf 126457260597442) (lf 1130496975025029142) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080077512) (lf 7969885233938512265236) (lf 136355080077512) (lf 136355080077512)) (lf 94568469200907))) (node (node (node (lf 1597603) (lf 13690912779) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 13691732026) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125297862) (lf 134702523875376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105589) (lf 1044936279357980704) (lf 2105589) (lf 2105589))) (node (node (lf 1433739) (lf 8486403079600620503068) (lf 1433739) (lf 1433739)) (node (lf 169328347742228) (lf 123158724870216) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066955) (lf 1130534362850115672) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 8560262121186212380714) (lf 3522845) (lf 3522845))) (node (node (lf 1777813) (lf 126455380754516) (lf 1777813) (lf 1777813)) (node (lf 9445602264933595480224) (lf 126458467762266) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1035953273856082082) (lf 6051207677487115059220) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 8191246185913173721150) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 112162668757046) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125765) (lf 1130493676758532122) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944113) (lf 828759098526138390) (lf 7449944113) (lf 7449944113)) (lf 1116978478823964700))) (node (node (node (lf 11074183301) (lf 1008926169741606923) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 136351925076026) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 134704134553680) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3187075) (lf 8781587015776552484896) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 10469687324) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 1117012568046501978) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391797) (lf 7674737344151785357360) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 15436447846) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1130491476795719692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118569510) (lf 7674566191972782178324) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408225) (lf 8191291225207982391364) (lf 3408225) (lf 3408225))) (node (node (lf 15100813471) (lf 1035933474257109046) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443769540) (lf 134702523744288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007251) (lf 7305793441184017317910) (lf 2007251) (lf 2007251)) (lf 1409163))) (node (node (node (lf 1663115) (lf 981879287236476956) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 8265123235300205346880) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1130531062570352702) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7969786164642314584102) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 1409076) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 125358956036180) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 7969687071156861091852) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 999903583229689918) (lf 3440961) (lf 3440961))) (node (node (lf 1279038238836817932) (lf 112163608395828) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026932878448541828) (lf 1130496974890811412) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7969786154746709934100) (lf 1908841) (lf 1908841)) (node (lf 3408249) (lf 8781623067663315697738) (lf 3408249) (lf 3408249))) (node (node (lf 12013838499) (lf 126450682986550) (lf 12013838499) (lf 12013838499)) (node (lf 121509793849541) (lf 1130496975964553252) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147495) (lf 7010483408616565243930) (lf 8121147495) (lf 8121147495)) (lf 119852807667723)))) (node (node (node (node (lf 548883) (lf 12483387450) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 918839889582620730) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1130531060959739942) (lf 7449731143) (lf 7449731143)) (node (lf 141303956185273) (lf 828759099197227040) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 385041) (lf 8043618171436002656284) (lf 385041) (lf 385041)) (node (lf 97318457409680) (lf 125357748027464) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272265) (lf 1130525565817438282) (lf 15101272265) (lf 15101272265)) (node (lf 3293463) (lf 8560289140584953397286) (lf 3293463) (lf 3293463))) (node (node (lf 84023517546408279781031942) (lf 1035933478955040832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926222913568) (lf 1117015860944044118) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397716005191840) (lf 1044936278015803404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244363) (lf 1071971072872398928) (lf 3244363) (lf 3244363))) (node (node (lf 6375612447) (lf 1008926169741606964) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 1103489670912180246) (lf 44535120453701) (lf 44535120453701)) (node (lf 909391) (lf 8560226080294565445652) (lf 909391) (lf 909391)) (lf 900805692213133323))) (node (node (node (lf 2483134469) (lf 1671179) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 981886979388653626) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 1130514568956166192) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 7969849211738563002400) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 13691486236) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 1117018065336205384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675210) (lf 1130534363923857512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 882806693846089776) (lf 3277089) (lf 3277089))) (node (node (lf 1777849) (lf 126455380754518) (lf 1777849) (lf 1777849)) (node (lf 4765294659) (lf 1117018066946818144) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 6125012668180596998164) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178841) (lf 8191291221909447508030) (lf 3178841) (lf 3178841))) (node (node (lf 14966841503) (lf 1008908577555300406) (lf 14966841503) (lf 14966841503)) (node (lf 14027399367) (lf 138001058578458) (lf 14027399367) (lf 14027399367)) (node (lf 663601) (lf 8781442895090918227990) (lf 663601) (lf 663601)) (lf 102266124582923))) (node (node (node (lf 319495) (lf 125359358738443) (lf 319495) (lf 319495)) (node (lf 846771849111306380) (lf 112163071623232) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6107586627) (lf 138003608961118) (lf 6107586627) (lf 6107586627)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619))) (node (node (lf 1712273) (lf 8486484144393913319452) (lf 1712273) (lf 1712273)) (node (lf 9224218816401005428890) (lf 1117015866581385312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087639) (lf 8559955859918876213260) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 8781560002974881234992) (lf 3359031) (lf 3359031))) (node (node (lf 120409073868947) (lf 5637586996) (lf 120409073868947) (lf 120409073868947)) (node (lf 11953868501719538221060) (lf 134702523580428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805324288199) (lf 7305649324896429572116) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539297) (lf 8781650085962545086532) (lf 3539297) (lf 3539297))) (node (node (lf 106113677893777) (lf 1008916274136809526) (lf 106113677893777) (lf 106113677893777)) (node (lf 1486237360290619402) (lf 1130512368859136032) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2023635) (lf 8560181045397803286550) (lf 2023635) (lf 2023635)) (lf 105562444922932))) (node (node (node (lf 1206973497100812292) (lf 11544002588) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 1103500669115629636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 109962706092086) (lf 12013756563) (lf 12013756563)) (node (lf 4228309039) (lf 125359358738516) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 7010483400919983849484) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 909834889216999492) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682651) (lf 1117002666804314164) (lf 121506840682651) (lf 121506840682651)) (node (lf 47833655337027) (lf 1130507970007253012) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121032777) (lf 936849887495585812) (lf 8121032777) (lf 8121032777)) (node (lf 3506553) (lf 8560289163674697580624) (lf 3506553) (lf 3506553))) (node (node (lf 12013887651) (lf 15301525558) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301325) (lf 1130514568150859812) (lf 121510062301325) (lf 121510062301325)) (node (lf 974935) (lf 8560009910810986151962) (lf 974935) (lf 974935)) (lf 442375)))) (node (node (node (node (lf 1204357) (lf 981890277923356683) (lf 1204357) (lf 1204357)) (node (lf 15436464295) (lf 8265006138411358617658) (lf 15436464295) (lf 15436464295)) (node (lf 14966989007) (lf 1130507971483648042) (lf 14966989007) (lf 14966989007)) (node (lf 9445854497302812229816) (lf 8781442900588476366880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 647199) (lf 864776895999770652) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 981894675970048072) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1103503968455868496) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 855785095679164458) (lf 3244315) (lf 3244315))) (node (node (lf 1319063) (lf 1035937877001551944) (lf 1319063) (lf 1319063)) (node (lf 106115691323553) (lf 15435874390) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 8781505939988143390732) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 1044957171689521246) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 1117012562409111604) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 1130517865746268182) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407076245678) (lf 5903651740395191353366) (lf 131407076245678) (lf 131407076245678)) (lf 981870486713761803))) (node (node (node (lf 4630814725) (lf 688139) (lf 4630814725) (lf 4630814725)) (node (lf 837764100167843978) (lf 8265123232001670463546) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556937) (lf 1130525564072607792) (lf 123709085556937) (lf 123709085556937)) (node (lf 210014640652382) (lf 7674728328156437577760) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3288473613) (lf 125354795237404) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 126457528238164) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 972878686393663536) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 14631141466) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 15436906598) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867796758692) (lf 7305604288900155785236) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359067) (lf 8781623061066245931070) (lf 3359067) (lf 3359067))) (node (node (lf 10625612834976808796176) (lf 1116994970222805046) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 119311039013061) (lf 1130517866014703642) (lf 119311039013061) (lf 119311039013061)) (node (lf 974899) (lf 972878684648833046) (lf 974899) (lf 974899)) (lf 11543412747))) (node (node (node (lf 1138699) (lf 1867915) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1035940077366984768) (lf 3288719399) (lf 3288719399)) (node (lf 119860928987282) (lf 1130511271360757822) (lf 119860928987282) (lf 119860928987282)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 15436709990) (lf 12685107357) (lf 12685107357)) (node (lf 105784551419033653416149022) (lf 7674521151578461880332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 8191327243009885143088) (lf 3391803) (lf 3391803))) (node (node (lf 8043618171440365453450) (lf 442420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 1103500665357533196) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 7305658332095684329492) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457383) (lf 8781587036667273412678) (lf 3457383) (lf 3457383))) (node (node (lf 15101075617) (lf 13690912822) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 1103500666699710496) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 8560226081394077073430) (lf 1859795) (lf 1859795)) (lf 5771788299))) (node (node (node (lf 112710479126669) (lf 837755296490635292) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 1035953271506518080) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 1130534361507938372) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293455) (lf 1044936279760633894) (lf 3293455) (lf 3293455))) (node (node (lf 29139004465171) (lf 15302230070) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691405471) (lf 1867860) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401054597152) (lf 8560009903114404757516) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260741) (lf 1071964475802632260) (lf 3260741) (lf 3260741))) (node (node (lf 88521223348365) (lf 126457528238132) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 1130525562193559572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 7305766418486741418004) (lf 136904835916005) (lf 136904835916005)) (node (lf 3416479) (lf 8781695132953935151192) (lf 3416479) (lf 3416479))) (node (node (lf 3557072931) (lf 1035947767908483126) (lf 3557072931) (lf 3557072931)) (node (lf 990906280989769868) (lf 1130534359360454692) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986667575) (lf 882806692369694746) (lf 7986667575) (lf 7986667575)) (lf 864793392365174842))))) (node (node (node (node (node (lf 548869) (lf 981886979388424203) (lf 548869) (lf 548869)) (node (lf 125355869642914) (lf 15033172022) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 1130507971215212582) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161192) (lf 7305649331493499338784) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 112711552966797) (lf 981870486713974812) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 1008918480139583560) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769429) (lf 1103503967784779846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227925) (lf 8781505954281794551846) (lf 3227925) (lf 3227925))) (node (node (lf 10537312403) (lf 12483657786) (lf 10537312403) (lf 10537312403)) (node (lf 105565935485086) (lf 1008926169741606998) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345490641) (lf 7010555458514021908492) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260743) (lf 1071965575314260038) (lf 3260743) (lf 3260743))) (node (node (lf 8117414157133615939724) (lf 126450682986548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 1130491477466808342) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 7674728321559367811092) (lf 128108541542600) (lf 128108541542600)) (lf 3506559))) (node (node (node (lf 1597579) (lf 981894675969933323) (lf 1597579) (lf 1597579)) (node (lf 7046832165) (lf 8486403096093294919738) (lf 7046832165) (lf 7046832165)) (node (lf 14966972615) (lf 1130525563669954602) (lf 14966972615) (lf 14966972615)) (node (lf 2105595) (lf 936849888300892192) (lf 2105595) (lf 2105595))) (node (node (lf 1433745) (lf 105563585773596) (lf 1433745) (lf 1433745)) (node (lf 169328347856932) (lf 8265123239698251857992) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558295504352788506) (lf 1130525566756962392) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391773) (lf 7969930282029413957674) (lf 3391773) (lf 3391773))) (node (node (lf 12416458901) (lf 1671340) (lf 12416458901) (lf 12416458901)) (node (lf 7121298999747529801888) (lf 9150593986731289870426) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789603) (lf 7969930265536739541004) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7969876249829001691198) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 15435874356) (lf 12819112095) (lf 12819112095)) (node (lf 57730333810761) (lf 1130531059885998102) (lf 57730333810761) (lf 57730333810761)) (node (lf 909393) (lf 828753600967917590) (lf 909393) (lf 909393)) (lf 1035913685531148316))) (node (node (node (lf 10000375941) (lf 704523) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 123157785346106) (lf 103915460059277) (lf 103915460059277)) (node (lf 941365585509941392) (lf 134703329247300) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248821441) (lf 8560181050895361425440) (lf 17248821441) (lf 17248821441))) (node (node (lf 10035389090458612408332) (lf 1008892084881113116) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 105016045559963) (lf 15302492246) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101304989) (lf 7010429357724455305228) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 8560145030894435418160) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 126459139424358) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 1130484879725854732) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 828750302298767380) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 7969885260326791331908) (lf 3277151) (lf 3277151))) (node (node (lf 10805829789) (lf 981890277923356726) (lf 10805829789) (lf 10805829789)) (node (lf 14564335817) (lf 1130494776672829472) (lf 14564335817) (lf 14564335817)) (node (lf 2023669) (lf 7969849206241004863510) (lf 2023669) (lf 2023669)) (lf 123156846174304))) (node (node (node (lf 1155211) (lf 94568469413916) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 125357211172928) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 1130522266477199422) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 126450683002964) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 7010456379322219577356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 891817192172601406) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 125357210992692) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649893058) (lf 1103472078591655956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076843046387410583718) (lf 8560054943508725055508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424627) (lf 8781650087062056714310) (lf 3424627) (lf 3424627))) (node (node (lf 2886000675) (lf 1671222) (lf 2886000675) (lf 2886000675)) (node (lf 981897982089117834) (lf 1130531060557086752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 6125039693076896153626) (lf 2007269) (lf 2007269)) (lf 136347495333899)))) (node (node (node (node (lf 286731) (lf 1035930178205564986) (lf 286731) (lf 286731)) (node (lf 3691307043) (lf 15435874358) (lf 3691307043) (lf 3691307043)) (node (lf 6375989323) (lf 1103500667102363686) (lf 6375989323) (lf 6375989323)) (node (lf 141303956299961) (lf 7305658338692754096160) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 139275) (lf 10469425180) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 109956934828104) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449987498056) (lf 1130534361642156102) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211543) (lf 7969930279830390702118) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856606773254) (lf 981890283426496576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028272) (lf 125359358738518) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441489) (lf 8781442889593360089100) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457353) (lf 972891881070067792) (lf 3457353) (lf 3457353))) (node (node (lf 2214846491) (lf 15301525556) (lf 2214846491) (lf 2214846491)) (node (lf 126457663258823) (lf 1130500273559961622) (lf 126457663258823) (lf 126457663258823)) (node (lf 1957999) (lf 7674755343157132083220) (lf 1957999) (lf 1957999)) (lf 85765531074571))) (node (node (node (lf 873787397950750852) (lf 119860458373131) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1342097980609806346) (lf 125356808503354) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1712209) (lf 138001058758704) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 1071957877122252832) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 109961632350236) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 1103509466953613406) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 8781623050071129653290) (lf 3178785) (lf 3178785))) (node (node (lf 14564139157) (lf 1409108) (lf 14564139157) (lf 14564139157)) (node (lf 9445602264933327044768) (lf 136354072559706) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474425541) (lf 7305586274501646270484) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539285) (lf 8560181067388035842110) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 102260219002934) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147973) (lf 1130494776270176282) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449747505) (lf 7674638250666331865110) (lf 7449747505) (lf 7449747505)) (lf 11543150603))) (node (node (node (lf 13221666949) (lf 1008926172627337306) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123812) (lf 900825484228100160) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5839167571) (lf 138002669437008) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 8560262115688654241824) (lf 3195139) (lf 3195139))) (node (node (lf 14026940557) (lf 1116978477548617756) (lf 14026940557) (lf 14026940557)) (node (lf 9224227824150620029098) (lf 125359359623264) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338139) (lf 7674512144379207122956) (lf 6510338139) (lf 6510338139)) (node (lf 3424565) (lf 7969885249331675054128) (lf 3424565) (lf 3424565))) (node (node (lf 120409073885339) (lf 16644407416) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 1130494775330652172) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 7969714097152671875092) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440993) (lf 8560226106682844512324) (lf 3440993) (lf 3440993))) (node (node (lf 10805813393) (lf 12885426230) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1130507970812559392) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 7674728322658879438870) (lf 2007219) (lf 2007219)) (lf 136350985551883))) (node (node (node (lf 1155085) (lf 1008900885000749084) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1026940574693539904) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1130534361105285182) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 855785095410728998) (lf 3260685) (lf 3260685))) (node (node (lf 10403111059) (lf 136350985551924) (lf 10403111059) (lf 10403111059)) (node (lf 4362592311) (lf 1035947767908483156) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 8559982881516640485388) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473729) (lf 1044939579503476798) (lf 3473729) (lf 3473729))) (node (node (lf 88521223397525) (lf 981894675969933364) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878649892996) (lf 1103478675661520916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121032807) (lf 8560081965106489327636) (lf 8121032807) (lf 8121032807)) (node (lf 3424633) (lf 8191327260602071187536) (lf 3424633) (lf 3424633))) (node (node (lf 15235063971) (lf 688182) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 134702523777060) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479)) (lf 123151745204235)))) (node (node (node (node (lf 548899) (lf 1116994971498381370) (lf 548899) (lf 548899)) (node (lf 11678310562) (lf 864793388674187322) (lf 11678310562) (lf 11678310562)) (node (lf 7449862223) (lf 1130534359494672422) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 7305703374689027883040) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647185) (lf 1026922980091314204) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 1035937872303784008) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711950553) (lf 1130531063375659082) (lf 16711950553) (lf 16711950553)) (node (lf 3326231) (lf 8781650069469870669862) (lf 3326231) (lf 3326231))) (node (node (lf 10604437650) (lf 12886310976) (lf 10604437650) (lf 10604437650)) (node (lf 106115691389105) (lf 126459138850902) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005126304) (lf 7305766414088694906892) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260747) (lf 999917876880851032) (lf 3260747) (lf 3260747))) (node (node (lf 2080595991) (lf 125358956036148) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1103490770423824406) (lf 48933166964805) (lf 48933166964805)) (node (lf 909359) (lf 8781587009179482718228) (lf 909359) (lf 909359)) (lf 112160655245323))) (node (node (node (lf 4630618117) (lf 136353133035531) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 1008908577555529786) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912858317001) (lf 1130517867491098672) (lf 114912858317001) (lf 114912858317001)) (node (lf 1810621) (lf 8191210140623480274976) (lf 1810621) (lf 1810621))) (node (node (lf 927837191354318986) (lf 1117004868243882012) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16711688377) (lf 126457259802696) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 5534689831825006821388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326241) (lf 891813893100847152) (lf 3326241) (lf 3326241))) (node (node (lf 972878685320429716) (lf 136350985551958) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 6272586620770541846548) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211609) (lf 8560226103384309628990) (lf 3211609) (lf 3211609))) (node (node (lf 8191210140627843104918) (lf 125356808290358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906183) (lf 1130507970409906202) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047094321) (lf 855785094336987158) (lf 7047094321) (lf 7047094321)) (lf 105564659515403))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 846773498580074636) (lf 112163071639616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6107586579) (lf 134705745166440) (lf 6107586579) (lf 6107586579)) (node (lf 3260675) (lf 828759099465662500) (lf 3260675) (lf 3260675))) (node (node (lf 11879587985) (lf 119857237147676) (lf 11879587985) (lf 11879587985)) (node (lf 9224227823600260169882) (lf 126459139686502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087631) (lf 8781316788803793485836) (lf 6376087631) (lf 6376087631)) (node (lf 3408183) (lf 7969930285327948841008) (lf 3408183) (lf 3408183))) (node (node (lf 6862900449933387776138) (lf 119852807667764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1459212463387459588) (lf 1130507969470382092) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 135805324288167) (lf 7674584206371291693076) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359079) (lf 8781560015069509140550) (lf 3359079) (lf 3359079))) (node (node (lf 123705863938193) (lf 1035937872303685686) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175256455500754599946) (lf 1130514567882424352) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023603) (lf 8781541974282720559126) (lf 2023603) (lf 2023603)) (lf 109955995041803))) (node (node (node (lf 1206980094371930122) (lf 1116987276057837596) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11745452199) (lf 1026943873228472384) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1103503967650562116) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 936849888703545382) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 11543412790) (lf 14161240211) (lf 14161240211)) (node (lf 4228309023) (lf 15033172052) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 7305631306099873546252) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178821) (lf 936856486981271620) (lf 3178821) (lf 3178821))) (node (node (lf 86322065875085) (lf 13690912820) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 1103490770289606676) (lf 47834058006599) (lf 47834058006599)) (node (lf 991337) (lf 999900282278887444) (lf 991337) (lf 991337)) (node (lf 3539321) (lf 8781650092559614853200) (lf 3539321) (lf 3539321))) (node (node (lf 15235113123) (lf 704566) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 1103500666968145956) (lf 121509793800333) (lf 121509793800333)) (node (lf 974903) (lf 828753601236353050) (lf 974903) (lf 974903)) (lf 442379)))) (node (node (node (node (lf 1335429) (lf 1035933476740448320) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 1026926280639512634) (lf 126455515504802) (lf 126455515504802)) (node (lf 16040730831) (lf 1130512369530224682) (lf 16040730831) (lf 16040730831)) (node (lf 9187586568371679461560) (lf 855785095008075808) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 647215) (lf 8043645193033766928412) (lf 647215) (lf 647215)) (node (lf 3557187603) (lf 1008916274136924232) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1130525566220091472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 999900283755282474) (lf 3277083) (lf 3277083))) (node (node (lf 12416458903) (lf 13423181896) (lf 12416458903) (lf 12416458903)) (node (lf 106115557171377) (lf 1117019159478976598) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024067) (lf 7674728317161321299980) (lf 6913024067) (lf 6913024067)) (node (lf 3211601) (lf 1071978769453793374) (lf 3211601) (lf 3211601))) (node (node (lf 6375596055) (lf 15033172020) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 1103500666028621846) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040706222) (lf 828747003898052630) (lf 16040706222) (lf 16040706222)) (lf 981870490002604060))) (node (node (node (lf 1155205) (lf 136347495596043) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 8486484160886587736122) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 1103509463866605616) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640652350) (lf 7969876233336327274528) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5435957261) (lf 1035913683047972892) (lf 5435957261) (lf 5435957261)) (node (lf 1414164371814629418) (lf 1671252) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 6124985642184786214924) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 999900284157935664) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 1117012565899018330) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161584323) (lf 1117019166726881382) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7674539170375017906196) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 8560289153779092930622) (lf 3391835) (lf 3391835))) (node (node (lf 10625756950164884652048) (lf 900825483422728246) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027399365) (lf 1130525562596212762) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 999900282413105174) (lf 811091) (lf 811091)) (lf 11543429131))) (node (node (node (lf 106507) (lf 15435874315) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 13691781184) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130512370872401982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 936849888569327652) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 16644669560) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 7969669056758351577100) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440955) (lf 8560262124484747264048) (lf 3440955) (lf 3440955))) (node (node (lf 8043618172539877081226) (lf 981886979388424244) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840344261) (lf 1130525561656688652) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 7674593213570546450452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 8191327255104513048646) (lf 3285391) (lf 3285391))) (node (node (lf 8265006124671624773776) (lf 119860458373174) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8043708269824413548682) (lf 1130522264463933472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 8781587010278994346006) (lf 1859763) (lf 1859763)) (lf 119852807651339))) (node (node (node (lf 112711552868493) (lf 864776894657511452) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 15302393920) (lf 16040452263) (lf 16040452263)) (node (lf 53332287348809) (lf 1130514570432561222) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223))) (node (node (lf 46732801122323) (lf 1409078) (lf 46732801122323) (lf 46732801122323)) (node (lf 864796144299262110) (lf 136354743648340) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212121) (lf 828753600296828940) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342661) (lf 936857586492899398) (lf 3342661) (lf 3342661))) (node (node (lf 103914386137229) (lf 1671220) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217785703672605851654) (lf 1103509461987557396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 7674701299961603538964) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359103) (lf 8781695136252470034526) (lf 3359103) (lf 3359103))) (node (node (lf 3557072901) (lf 14630469686) (lf 3557072901) (lf 3557072901)) (node (lf 990904631520952460) (lf 1130496976098770982) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 999900282681540634) (lf 16712130791) (lf 16712130791)) (lf 900822184887795723))))))
set_option maxRecDepth 524288 in
private def p31282 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1eac27d042d002e315827d00ce1b5c127820b0c52188c00f8029005a1af462080a5016606340da81a701120f9c0c2816107aa06c400543d580521af40f0862b04fa1b5c127806317fa014c63e8bb3187a30d40718417093e0f5482781408d3f1d7c34f4c7d8ca204ac625465184ce018c3118411127a08bc36186510cee02840608bab093e2f8a620c27d20752ff6315827d0dae093c3128309170700a435e802d0c4602cc0da81b107ce2e145cd8ba3093e24f2005cb8d179230645d88c2718420304130806101c6105c24f800a8daf18945fe420b8c56189436b905100ce082c5c1827d2052093c5fec1f1047d2e0e1058bfd20a2409460b82210446316c6208cb5007e016c18e83c507760f2c090812b07922fa463e8c8f195a2ea45c18ca31f4a11bc27a845f15c540a631290390601082e82886d7048a09246158c4100c6096c105818d036a06c40d681a719622ea45e18be92052014c06080a10182316c82e903c8417082c0b090491786316c82ec13102562fa40b18b82a0b3065c087502f82e24122105d02f041540ce2bf8208a05f40ec13e8c1700aa02d482886d7049231040609033048a30ac12d80630c4a188c180830b037a1abc3268675014240a48175051a0a202ac82e505196c21b5c82a831d17d202ec139805f20b230ac828905d036a06c40d68cb117522f0c0b28053205240cc81e80a104c6085c60b505d8dae4154139862520b9414636b905504e61894828905da0720c12828cb610dae415418e8be900521af45e1816520b230ac315825503d2305c1318055005a02ec819805f0c4602cc0da81b107ce32c45d48c992052038c24f9050a0b71dec34d505996c21b5c82a831d17d202ec819827300be18943118241047e2ff4014802d006a1af45e1816500e219a4326869920b20c1405981b503620f9c6588ba91932038c24f8140a0b31b5c81c90558c561894129825700d609e482a505784ae41560f5823ea0a7108c27547018ef21c02828c14101421c5e34d86598ef619da005c1410d361a7c32886590cee1c5c050800b07a10c760d3862504e60c74182504f8d3e1d7c38b504d8d5e06fa81ec0e300a640f2825c0a1205740ac35750498c4a188c823c06902b5411631586270c4a0c04821c30904e60cc2820c625034e0c64182503f81c6028481ec6750cee19e432686510caa1abc34d8691037e05042668110a077189418446bd835a4042349c6930ebe1af2813c6b10d0b1dec34246d7a04e189418486d704fa09cc60b8c410442081c5fe5039862e316a81bc62500d640da7e5c3eb07c51afe0368fca8cb7196c35f502d8c4a188c816503784f208ea105cbe9206e316a103c207003e082a81bc625206b0c641805033831a1894311818f03222f0c5d4903180d240b2817c4eb196140b6077815ea0571de433a50298c46104c2079013991e3f7464c46d7a04a0b9c814827d04e6305c6208225196a316c80e805b026a1b5c80950298c4a0c24813c1b5035a069c62d8be9178632c431586290c4e04d40958cad0a2a2e0c0c284f102c621ba812c62520470294810c0a70611407e13e876183d2085a331c6630ec140762ec85c90086011429d501b9f12181280cc33b0719405e010802d040940560228fa2a027404c2c1894ea027189c2e885c90c32253a808c6250c46403e034815e9f1b109c27546d78ada199e2f58f8c8607109c2884301860602c4180465f85821b6c36e86670cbe1b2c3b586d7054e181c11182b09ff73fec36d41d585c213240ea46658cca1dd2806c5eb0c81402e3b686cd8efa1b32330c76f0cc21bb41875009889e118a2fcc5f906f211ca803c0b509d140160f7802e8e9f13e4227874f0e52118a801c5f70c81400637486d58f021b527ffc4f70e4e1df43a646cf8d9e0c4433086ec9ffb1dfc7fdc7810d953fe614d821105611d9e3b385c48e531dc4394473d8e7a1e043524ff78f021cf27fac1d90a353fce33086d905653fc631282d105a60a8c11c4fef8ee21b3a7f6c029005614b20eac1d500fa061a7f5c2e10c713fa613b823888af114422b835100321bdc3bc864a889b13dc3b787710e9d110e22180a908993f9e23d8fe5889e11827f1c1ed03d63f627f0c2d11fb201ac0f5827904713f7e2138fc29fbb01b4210834307cd3f6e56d856f15ad1886321862085ab189416d82d49fb3189416a4fd785be18e27eac7071fa71d7c3494fd18366045a7e7c0af005d07be0f681ef0bc53f3621083889f97108c1f34fc98c3217fc1c84fc7885602da7e2c0ed08b93f0e0d484e29f8319143104fbf8bfe187a7dec4c508013eee1e4805a9f73124c3104fb78bca18827dac5091f6710742254fb18162077a7d7c58d0b0e17fc30e86270bc53eb6069805a9f570f1402d4fa98ef21c727d3c2750b413e9631386290a35141e28385010c713e6e036833d1f35139619d838a89c3139405984e09f2f106c7cb4fa381aa3e861df805a9f3f06a4284841d09cd3e7620d83b507153e6e1f4841907bd3e6620d83b507113e5e1da844a9f2b132417186389f27132431c4f9184f608ea7c7c4c50c71135e26b84a9082218f2220c43b088202da7c6c6071f1718fc7c4c76b1f0f1e043bf4f8584fe085a7c1c5f10c113d0615082e9057d3a0e7a08f2d0a8e3a0a10fc1f104ee087a7c0c4cd08a6128256ac43315a9) (ReplayFast.packedGroup 6 0x290402e90b7217a0b9c2ca82b7149a28cc228831d0c121db43be873f0cbe128a2cac62b0c46189c3128bb521ae0caa18ec62508fa28ea18cc6650e59057e138876080bb165402e8bb70c46189440a831d16ea0c640af801d02b618ac31486270d22319c519845f18ba1b1452381d30316146c0648fa08d8b189423c8a3a8d23188c3128c4514821a4452384cf09c231aa348c625092e125415c8a4d145215ec34843198c46189418c8a40863b188c3128a4101d2404418cc1af0cbe31aa02ec5950c4a258418086c5063206b4184827d04e6017418e8c05185e08845f8405d8c4a16544dd896106021b1418c81ad061209cc140827d0bb2174402e82111496158c2b686918c46189452082b70d22293218cc6250c5618a45da8b630632061444c810114651b165a6812b17691a46326876b0f021dfc806865f89aa28ea2cac5950cbe07ec844895c8cbf197c31290c70b2a1a4436281ad061209e44e783170c56093c47f46c5939e0c5c18c86c504f209f41408bb100ba079c83246c58c4627fc3128309036a432c5df46918b2a25742ca829d05821b6c37187810dea1b2c3b587890d8a1a4450846c58b9217642f58607054e15b40fd853714191a462e485d10c4e187424b89f7216a281a32fcc450b2a25748638595139e17242ec829d05821b6c3c086cb0ed60a9c0fd8a0d0a6e15b432682b7142119362f586068b2b431c15086df03f616547fd896a8b2b1b7c2ca8c45063b19345da81a7063a1af48178029003a4154102464da08a06b45da45958dbe18948668319204a0c5c32f8309015a02d412c827904fa0a0402e820b041e419462086bd01ba16545e58be7206e19322cac05d00aa082c31181350b2a2e3c824902d183230ec11786c50ed21a44088846d09d630f22cac6290c46189c11280c10b2a06440ca9087174640dc28d84e68b2b1654614506584162eac5d98bb1018241942ca465fa19a06b40da8bbf0bee188c32f50cd8dbe17dc3118bb721b230c419090d3035e31ac32fc2b7219a197c86750d380d2188c312815f02b618ac3148029003a03a48698204a1b301a431586230c4e1894141832d21af068c0e8815aa1a709240c5405d80ba3002868c78321931df439f46df8bee0a8486482c10dbe1b8c3b886f50db21e24158821121a2433432050d1a00617242ec90d321a2188c59690d589aa2c72869c6231652135458c50d18afa14da867c99b09aa264a864c5f70cbe4324303876d0efa1b7485550c98b9217642b685371345197e150865ea18f432415090c6a19b188c59784d51641432e26a89f6a193257414e90c785821b6c3c086e9218b0a24187476f8ee21dba33ec67d0141430e39987530f0d1c9e3be8726a1830a7415450bf847e307285cc625149142de1858625217242da85ec6252177288c85cc2f305d6273a85bc2ef137542d62fa84d10c8142ce14e82a6a16331842088c6ea15f01a4312823d047600a40589010a15b068c8174c4183563102855c2a105e60b02854c41f0b3d429e3c0877f20194296215859ea147107c05b50a1835a0c22839c0c920e5427e140859e969b03a435e4b4b969a427c5a381631695427e0b4816516c52d365b28bab02ce2d3284ec625056e0c0284dc30905024266059859ea12f100c2cf5065826204848325089853a3fea832d089170a063c5c34c29985240dc832459584ba01540318595212b08bc05086590d85424e05980b50611422e0da84eaa083188c6108fdd183d40d60f3854704291aee3b486ba8c9b16bc5ed405d8242002c02e90350416188c5c5864d0322067c5e38c131f3e425202ec62500ba01840318baf17fe06b48205035818219560988bc68c9b002c5c580530416424c1308625014219d433c864d0caa1abc348908b206a2f1a84ac5af1819422e84580530c4a188c08883010616070c27684e109a2304a849c623082210546058fdd1811424602980a120720452845c0dd01c6422a7fdc2a71ff60b02847c7810db542362a185471919422e35e8bae97cf16b45f350898322065c5d550878b5a2e9a842c591141d420e605854718fd19ae3bd866aa103320483c8c9ea0ff0124044507d8d7241ee3bd86c2a0f3109c8275077831e0594050807320eb19d43bc8668a0e7019c01f8088a0e31894525506f8c5618a408e906d82360612835c62b0c5200fc02081889f9710647e550698822105463f465d8e16028432e867ea0cf19e405050658b5e308a831c33520c302841bf867920bf1da4382505d80aa015c6044fcb80ce188c7e55051867211c41c2504f8c4613aa824c62500c2018c5d98c192083404413c8029047d40b60c78191176640b45c74c4180d240b2328cfdd1911002e105800b0ca2310281fcbb91fba2eea81bc0431f752e0e2d78c4e8daf01b420c80b68ca3415481b827d0c5618a4312862320820c2410b80ab016606340da81ad005a07840c383e7170619445e58bb316a630f481f8c348ca3014c63e90490ca209845eb8b59177632540608165082e1b5a824c62b0c52061c3118b5117622f246108c27207f059424f886c970702ac5c1400b84fa1d840054c418c56189c3128c41034e0cc4180503da0720282814d029014140ee3b48690a0731a443b48678a05319ec7e9810e9f4b0ed42b04cad8b5e2ef263ec06100c62ec25fec7790d191b5e029903e8017)) (q (ReplayFast.packedGroup 6 0xaf431d8a3f182e151465a501d8792161c80e805aa2af04748bb902ea1d332440618bd696db127c8ac484f98c6030c5e7469b823a213c5d88c7d0d362db2612c03f1f592db631184eb22011a6e5e48c21185610445ff805522d61a6c05080c3184610748748c268d3730ac2088bff00aa19e43b487050d36309c8ab841d067245bc611837f0736048c612469b8cee1dec34d8b6d1839213e08e8665184609d40698bb1184218a43118627179245dc89380b70a2e309c24f884ea2d745ac1328263180d45ae8b58c1ca2ef45dc8bd517d893e31528bdc0a922f309d414b51778c4e18ac090832a96db127c5b646898ebe1a228bac273061145ce2758c94a1db0c340de50d9a1b243b460c517180c642428b7cc2b0a8e2ffa8b6c63b177d45ae1348bfea2d300a439f50f3855e43ca0d0c19d03422e8c6208bbea28b301c63786230bb217442b5914518bd438e82d8702a19b43348715165861a438a328c6230ca1445e88b8c2aa26f44dc8b291670c7645828b3cc630836317a8b2d1651946106c6475165883e10a464051638856107c64f484f89e6213a8b0c6230c4a309c15e8a40a2bf2dd40e143d786720f5a8aec6231615456e59284d1161545663118625147a134451a5157984e109c60f51558332066c6355151885e18a431381b909e6145c8a85153979e09945e451518c462c928a3cc6f180e188c2ec85d106e2451a8a7c0db2295453638187138ef61c4a8a5c06b04de02da1f1c06d07c545265ff9045169d451e2b591458a8e2cb28a1c7030ef61c4c1e8514196ae411460e4b6d822e066405a80af00c2189401480dd01ce08fc0a28141057a2db281cc0a12072044289fc62318c63e7c5e7513d819a44d289dc62307cf01b41f351398c5201bc1fe8625145944de20e8427190144d613880b6a23b44746514b5b96b6411461151318d861c4c898511d86e217642e88625223a303286bc27f21ad448e0cc8061224544ce05480b5052944c6030801707a544be13f859ea25b10ac817489b861a226a88bd117184544ae20e850509cd443e8958c7f183e10148878c80a25710342038c21221e3242894c25f04d23002893c623224b10ac275512381c60abc84851218a82292a88fcc13196217642e88625191244762b5911b8a8e292a822c26f2089446629f821aa0e31644838813b11cd31be1058c6ea22f16bc60c511581520a5a889c63b19314446312806b04f608fc0168623084a0f9a887c41f221b09ec2cf510b996211c45d451098c4631ac5c984711615441e87f8c98a20b309c5a88c23093e3f2c61051039732307c62f80e3057a0512880d0f7183919fe33f80a0a1ff18ec64a50fd9746127c5cd50139962127c80950fb8ed2194a809c623202543e63118c5f18d63f7424f8c60a1ef43d46154b6d9792058c5b650d385d206f2118c26521a5005e13282bd002e08c287ac63b184d43ce2389090a0d341a4647840d193143c633a80a0a1df0c3415e8900a1db436412f8c1ca07f188c2078413207d43ae875826b04da301a875cc1704d231ba328c651192943a631d8c1ca1cf2ea431185d90ba218941188a4b0d8615ac3bd8fdd0cee2e6c20880a08ecb06a40da8bce8b8b1df43b285c4a1cb0bbc4d850cd85de4332871c6230c4a271c1798a1aa1c3135450c50df8642301286ec0b321b702c42cf50bf816202ac31281e103ce42fa820c6290c4e018c02f806517922d4461090411f9611c428b8c2309e6211286cc26504b630c286bc55f0b45434e1368c2aa19f0c2c14b50cd8c46189417589b2a19718ec615502b814240ac0e150c7881e0282843d0b71445196600c80a10cb2193a83fc7490d8d41968328bc29f4307ac7d05075816a112a832c2bd18551bee3b486faa0ab07ac129470b8dce1c2a824c317052d41160338625048608ea817c2750b3d40b683a80a0a04b07ac102500d8ef63fee33b80a08e2f0af40508717027d3ea605084351f5219d20adc06b02b53e86312806b048208f262ec0e3021d30ee15e822c9853114c26684a297e309cc1824b6581622d925f3c06304591b06360877297bf4044074818a97a70bac187415b8c4a056a5c7c7830dbb1df436e4b75a0761aca5b2c0a5052d2d8e31486230c4e1384275843b0a3528a606b82968feb1c9437386728dbf106c36dc33b071119c636387490ce11b1613882968d1b0404530465f80ce0334124907e8b2b077428d431d8ede1bb20adc1f104ee08fa02ec31d00ba0bcc3158595037218a4362815b030a2d8c36f888e82b71b6c0d7901101ba01a4311862502b6058402e831d0d8a165432f82f30fea42dc0c9810f0d1a1de435781c109da138236dc05d063a1654179862b216e42f431382e703720cac15b81350db5197e17981b90c4601a4313862b216e42f4173832d0c52189447f828d0cbe056c0c5808713cd197e620865e8eff092414a473f84e2085a360c7630d81165602e831d05e616543fc86c500ba42dc85e86230c4a07440e5888f02b62d8c36fc95d020227ba2cac6c500ba42dc85e82e70c56189c1958b650c52189c15b813514222f7c4f7845f090e12245e98a070b2a276236dc62313fe27bc50889f709aa11f465346c580ba0b9c85b90bd0d2318ac313812502560caa332c2752151197e05981af174618ec2cf8ba88b2b0efc28d431d8c4a26ec2fb88150c46) (ReplayFast.packedGroup 6 0x411411f83fd136207840718b6313ce127c65890df2199068609e80b3205e43ac834905d00c218ac31381a5036628fc8808fa102420cac866849f17f6327c5f1904516be02fc01a9076827b068409e8bb71786195483c916c8cab04f40d08bc3175e2edc2ec85d10ad62ee42a388b11f1a2e1209ec1a10c4a04f4035826f047e195463780d3016e2e4c1b890e922ce16ac6364b93827a08ac32a91411f422fcc01a8c0700aa06848588c6f18c20184875862500d609bc11f81e118be0ce42a388b11726038c0cb80190c9e1dec33b87030142414405f80bb227e31aa32ac1a10c4a04f4035826f047e007c822865506e241e45d180d3116202dc81690e9202543ce2d58c90a02718a41fe89b1202642141578c0d0b563052809cc17055e404a874c0d3003e42061dd805aa05b034c1c3805aa027188c80989de9747036c20d80b68cab0684875813d00d609bc4588ba318fe19527c6c2af141d1956314904507fa3e84030906920ba08ac4f38cb1229230345f580bf006a301483b865499630abc5a482f322712e8e0d091070c4a04f4035826f047e068406985d10bb215ac05b842d203a22c400f8c8520da016c22082f3174532162e885d90ad6188c6428c171812304c60a849f0a8227f2642c623190a27f44f8908d2216323a642c49f196242345074c7f81b62dae20e80b69163189409e806b04de1a6c11f41a18c4a04f4035826f047e4114314866507fa22c4215842903422efc5dc8bb7175e1a6c5c282af08e227720d0c13d116210a42158629208a19941fe862500d609bc11f8623034231846358c5f0d36127c5c98471158522c6137859e834301840d08665027a01ac1378625047e4114115912d221e1a6c4588c0b173631fc6488b59192a09a415780e308e202fc84848b1a25a40bc054905d00c218a4822866507fa1894035826f047e078400f8fa1045618ac31189b101c62d8c24f90cd00b6321434882af03122dac8a481671161321631189f108e211b42688c85092a27e25b1cc9f19122fec5af8339006a02fc03a8019145743ec33649b18c520ff4311862521fa28ac17989de8d3700a408b4651a05a01d209ec5d90ba2189432881a100ba06648aa8c0718de41e42b58c5f228a151c09e8a4a83431a6c5db912d03411a6e89691548ca331f431186510d3601744d88b631f1a034c6228131210213ac873c3710c4643e45b083b500b6010401f906b1696235a840c427226d3e363119081193218ec7c68c94a1030af43118625173a42045208b9d0c4613ac8365081884e44dc837d06d22c2433431d832118b541b624f90fd055e304a5cec2bd18492d8e34d805d0ba21764312856b173a31846038c5f18de034c2a391451496127c09d8c6b188a239c835805b026a04c45b14b9d8ba21a6c2ec856b136201743288625057a2e746058b9b1932420c15789b8973b26c434d805d0ca245ac63e8be9209e10745ce489190fa0bbc4484b9d857a2e7461285d10bb215ac3128b99216e30141908a22973318941578b9922362ea25cec2bd20d241746128b9d201b30348068bc6973b41740f382af17322e1c5ce8ba90a8e030c8734c258c4a26ea5f4c2bd147e309424f911e93631a6c3288623183a2ffc5c68c2b055e1fe47c690f4906300fc02d47f98bb2174460f856b22de283a34dc05d0ca21a6c3fc8371085241e433282750c52188c06980b700ce0ff44d890f9106126c631282bd10291fe68b58c7d0c464174817912d08061fe46308c0718be31ac5c9833908e2127c4f8821122860e123fcd12d205e199431282bd0ff2309487e8be9181631fc64a82af08e226c2612d0cd03ba2e8a5f4c62521fa127c6098c89055e26c42378133194d1fe6201905d0c52189c28b8ba321fa1fe40718c0b18fe325487490f29747188c31289b322b2304c1578ba28ff3100c24f90fd18262f8c8b180e3055e030c814469b84ea30746108bff171a034c157869b08521fe405b469b971a188c8968c1f184e11c424f89f08ca3047434d915700ba4474836907906e245ac3118651179e43e45b083b520de309446b816516ad2d866358bcf0c52188c31385172302318a328d07906e2017463e8b6117d218ec3284be9857a41e41b886230c4a10444088a41093e44c45f1877b0cee028405d80c316be42041da8c2496c30af483c83710c4618945f4901319460ed48378c25112a05945b04ca3996218a43138ca2a0db04742e885d90ad618ac314862522e6301c62f8c6f228e151c525813b20da239a8b9c62322fe326431d9172a2ff188c2758a3f857a28fc31d911e947f17442ec856b01a618a43138c8f1962127c51f901d1947145c8bf8ca2a23b047488e917b8242312a88ec5d122ae176463e869b226e41e42b5841d099645ac312911d180e317c6378547228a292c09d906f11cd447615e917b223a42028bdc2bd0ba217642b5905d080618948bd913114961dec33b80a101862f1c2a38bd4a2f7100c60b8be903ce030c8bbc0a1045b19dc3bd86c3045944de8bb8371083645ec31386290a2e100c8b5913718d6304c5f18c9f00aa4036061900d226144de311849f226e45fc5e7918189e62c928bfc6230c4a0af431d8a3d09e62fa28bbc0a90bb217442b5842d085e40748bb917ba20e31828bbd17718d60af488f51778ba217642b5849f226e451451fc6230c4a))) (q (q (ReplayFast.packedGroup 6 0x13cc0e1413d827a224c09e807118c201845e7818f147e42c45c38c31179e0304603805504ba028433b877b0d862df406a83c91712016c60e801b17052e2612e81e7045d2e1e6378c31170b16b46364b8381aa18ac31283c9206e016c00f803f04ae08f25becc6f186216bc6314a3f94da28fa5b0c27b0b452d5e021805a94db10ac86d904e947f189c315832d18d6127c61882890c4629ca482cc6b093e2d8209ec13d00e2188c51f89051f3e2d5c5be8a6d17052df60988c2e96db189415e908696af04c462d4b4f884e15aa482ca3f120a2d5c51f8b4f026231525abc62700e218ac1948a6d826228fe313862b00e20cb485b90bc9447189451147f989da070a11dc165114d08b6035862b0c4a415c11d413d827a08b43fc8904845b08b413d90988ff318ac038822d00d609ec312823b047e07ac12b813d019602dc215813122fa1fe209ec22d0c4a09ec035823f03d601c409e8c0b186a08845fa413d80e208b413d90990c5601ac13d8625047608fc0f58257027a10ac06480b6827b189c315832d0c52188c51980c9016e107c28b8a3f181a2f1c09e8c12947f189c315832d219a127c1108bfa946718a431186270c4a2f2c61e80c9093e02dc20f8517186e13cc53682eb147908b686e822c909f0ed402d422d80e208b442789058262312a427cc21057a30d431586230c4e0cb45eb830d224a188c3128a1b21c23252116c071045a241451f8b57109e0af424f8a3296c718ac3138b5f82620ca2519c1330c463e7c6538625145a0fcc0928c7916fa117c5194b57857a01c4315862504a6241a51fc6231f3e28fa5a9c2bd16bd2416116841f0c4613ac482467b8cf60282482c6270c5601c419686251162241415e8b5316ae127c5f18b5f861a288a5abc6270c560cb48664b53987a2d3e24f90cc920b01bc313862b065a10bc60c8bc9220a4592458c62b0c521894129818711620af45a78905093e43bc5f149058c4618944824b4f8c4618945e58b53187a059424f88949163188c60c8b511792309c0b2830d093e227a116c22d116204c460248b1845a2ffc15e8071180218ac31186270c4a0cb45e3830d1436127c8928c12845b01c4116912700aa44a40cc8a3f057a079c4588c9f080a018461e80c522ed28fe61388b1893e213e09887f98c56189c19490cc845b01c4894862b0c46189c196912500aa06640308691057a079c11687658eca30dc5ed8c9f0182431a3b2c405014203140618bca8d23189c31485170c4630645e48c27184604f6186849f09e629b2038c05d027a02c4055862500e21a446038765183a3e8411f8bf321d2088c63647658d2228fc85890eb027a301c85f8071031a02943fc88b10eca213c1da883100aa01845ab80bb2129213e09e869100e2301c51f87f9116206a485890eb217e0154030818d109e42525a4c33b07620e2a458c1b7112704c462247f9814a06940d990e68d2301c409e80b1015617642e88625147e1a446058c990ff22e6c1578b9d184208fc01690e90ac6325c7ce90f28ff345ec348ca3f00e204f405880ab0bb217443128691047e00b45b18625027a02c40558691047e00b43158629169e06a482281871f4208ac2e88b49147e01c405985c90bb2189c1fe90e90ac614dc1c583b90c321fe484282f311260abc89c91488ff33f6c65a4691827a2d3c0d48b4900e202943fc83b5106218ac3148625030e22c415e90b71132288c3488b4a91632ffc5a88b8d17920abc0b2888e8ff306a445887f8969f17445a48a3f00e204f405880ab0bb218940db8b4f208a08fc0168b5f16c743a42b18f9c96bf0dc42ec85d121d2158c8094b4fa1ee0af48378c24969304f40d280a5016218ac313812106560a5a525c49f0c76328a51fd0dd027928ae09a89b18a361382458c1a9014a18a43118627007e138402d8881892a146a3fcc62b0c5218941fe818711020af46128893055e2f1c3fc8b4e912718945c387f9169122065e48bff16a22e340b282af11011fe60b288928cab13cc51e41a1857a2db2038c13d00e231842e88c07016640bc6378c5f0a8e17642b5862b0c5218948a28a4b093e04ec63588e7188a06a4095818480e3174409e80b3205e17642b580711816326484188b1016640bc32a8c9880e3068409e80b3205e17442ec856b20ba018405280b1015618ac3148625147e2d7c0d48b630ff208ac7d09045047e061c0f089b1170a30245c58bc722922fac19c80e302ca00d405d8019145601c25c2c2af171240741118ba6936326c45c28c090a82407460a4b859362407484649b18c4618944dc89fd027622323fcc5d10bb215ac31287f9203a26c46048bff182a0af48904b638ba217642b5862b0c52188c3128c171752323c80e82af196a15144dc89fd20ca04ec822818711192d7e2e88a3f034204f4059902f0bb215ac05281b7203a321483681cb219928fe09e862b0c4e06940d98121065645f486641a18ba204f4059902f0bb215ac0d08c0b1932420c32a88b19f1a2e6a32ac1b321fd068609e80b3205e43ac2e885d90ad641a482e8061031a068432a81a9116201bc82287f9136240348a449b1855e2e6415e8b8c8ff318943fc82bd137522c6315862907fa061c4588b4f178e44e40b282f3110122c631483fd1962279a32ac1a1027a02cc817905d00c202c405586290c4a2fa40db91011f42) (ReplayFast.packedGroup 6 0x18e25a5c5510b412cb632b835294db11c408a4a4b8e22413251fc2810b4128f622f8104946f3f8c1024a33836a138a515c2bb05fd288e29f839093631514482c33506fd22c638e84349133038c0c786690cde0f5c340813f037a0aec18582fe9127033c1f9808c90630cec1b5481180e619c411747818de60c421a0c341067e178a3bec281060d1dee3a584f68ef30eec5ab465180be194222bc0bb20ed115622a84568ee3018c61d4769899641023b3c26922451d8e02b90348ebf103c828475d8bca3f223adc6251fc108ee0c8823a8eaf17947dc413f80c204fa03ac05f00e901e602f8078845f018c117414180c205020a2c06102890e0602b838086ff015c1bf43d380ca0f4a1bec05706f90e1602b83848707015c1c1414380c2050a10ac0550429045602981148223014c088411380a6044a087c053021d0f4603283d080e7017c039407780be01da3a9c7710ecd1d463b8875a8e631dc4398470d8ee21c3236cc7710db11a9e3be86a68ca71da432947398ed21ce2343c7690d0d1c463bc90f08c971de432546f58ef21c42379c6f50de51b8e37a86e28da71bd436946ad8dea1ab23a5c7530ea11cce3a987328e5b1d4c39646ab8ea61aaa063c763018d1d1e3b1875c8e1f1d8c387473b8f021d5a373c6e70e951c9637387248dff1b9c37f46f98ebe1d1a35ac75f0e751a063af86b48c9f1dec32746578ef61be2063c681018d006632b80188ca7194c00c464f8c9e0062325c64b00312026071805320b11a660c786988ff301ac7f446218bca18823b2c5e51f7d1d262f28fc08e3703547cb471981b23ed21efc06d07bd0236033808c8a6f179c29b43e180da0f821f2c06d07c908fe035823e847301ac11c423d80d608f2168c62505a118662f28618896f188c25b44b98c4612e225dc623097512d631184b48117019c045408980ce022229ac5e70a6914f62f3853c8a73179c29c453b8bce14ea30dc5e50c35187e2f2861e8c3b179430e42d78c4a0b5a169c62505a50b3e31282ce82b301a40ac415780d2055a0aec06902b912f631184bc8e0b0d0c7e646e580863eb2363c0d5206d1b0e14090a28d3301840708163027d060e32486388303060c31b81808d23191c16f8f8e8cf3066402a82af18b919d681d86e4865f06a42744327865e18c4193465580ba188c838859116591726373871a87af1de434c436d8052085a11dc0df021d08c60668296814300ac1b6407180d206bc63f4017802e04e402e401780ba01c46228131002d01c60508b6d002e01c45b1413d83d23e12038c0a116da005c0988c4b00e2005c0ad80a10c56057c1188255007e047406b873f03c209c410e805b00ce072c89a8403070e04f2118c0d704e20a5209ec017026209940cc807102b631f431181dd09c230ec36387490d421c648be83d722050286038801702b604c460d401780e2056c315813d002e3184050823101aa08ec02d8041008600fc835824f169621d211dcc6f18620f245c24231802e3184038813d16fa028613f90a9225e10ac48240178c4e18ac09e832d00e2056c3128017186a2f5c5a98c20802f01c409e80170caa028415e823101aa17242ec8fa300b60f2429a823a8ccb07a4104423b857a42e2050c0d50c4e18ac196815b21b230646158bc9061a02841da8831179218ac314818704762d42050c15b18322f24186863b184e0304208819918fa188c60f8057014219d43bc86af0ff2138232ac071027a189c315832d02b6005c88b82bd0462195433286230cef029405484ea8ccb056c313862b065a1954314862300b626c4311849509c119563488a4b057a30f45f1830d1445005e038827f2152005a118c625008200fc8358b4b1131005e038889304fe04f4313862b065a06640ad90d918fa44bc05780a9016610ac4588691101228cc01f87650cee19e43bd87690d861c1400b859b02b6224c404853f0aa608c41c9805a846319541bf8c810b6e323209ec665027a01c440880d304e2056c315829502be08c412a481181a609c431586290c46189c14b8a2b0655199609e807104e2429232ac40d080a32020d0c39d20c104f609e8c6118d6034c24f90e718be44240918c6708d6457209ec07102b604f464a8c21057a444c64a8bd70c52188c31386250cca145c64884f3147a135451b413d80e204f4069915504e2056c63e862b02be06841188255052908c606982710bb2174401f805b07920ed42b0821c834319540d08be3018610141184655993e292c61142318c4e18a428b82310c4a19540d08c27057a079440891768343292c865413d80e2056c3328a6d147e224c40481a1027929b61329153184e308c24f9150947f09c484b41a18c4e18a428b815b147e327c0d08c22947f056c0618bc903422f8a404c6270c52145c3128057183e32246408bd5057a13cc40448938852435a09ed15502b631f409e80a08cab188c3128bed17f62f1415e849f0ca904f633b877b0d8619d43bc871d0c56057c069866504e2056c63e829504aa01bc01f805b07261cfc0f08c3b16b62f2461384f3086901c6038813d02622ed2038c13d175e01c45d9889314da28fc5e18cad17652e0e0358f90912701c409e8bb7175e44a45d98bab01822eec032819300aa2efc81f80a10cea1de4357830d112628fe06a8221044a2eb481b8bc091272efc5d580c1177a)) (q (ReplayFast.packedGroup 6 0x30ac0394b6d85362db27b2c28906293a5610a869302293a2e7b28e951d16150474b4f65a2723d942a18f66a27315142a38f7ea26f3c0c2a38f1ea2631dec320512f8b2218f23bdc77b0f0d44b6177900322530c3c893c6f30f113f6e1718fdaa24b130c0a78184a247130c31c51218a46159a69bc6351a6d0be60c982f8a23f0b6c168511d866a0e5c1be511b880a0f441a886fb0e29445e214838aa2270fbc887c33d07bd442e070816702813e4e16e8f92a213127c0a2467184b619c2883c19701c60452882c34b0bc5440e051833d009e00ba880c263042943fe07981169ab3032402d4d55839243ea696cd551ab211bc696473d8432009405b416b8e7a05aa87ec62505b218e27ebc6471fad3fce2e082aa8b7716ec2de8ff2a1f7131c28b50f9834e40f287bc20b0502166a3f4c5230fd143d629b853500a23e32879c2e3010e094a878c35b06c600ba050c01d014143be1778310a1d715cc43050e78bfe191430d47e98afe14d23d6c7e902021eb2870c06d00d2130c25c50df804a085a85bc0af014601b403390b6a1b702bc055806d00d2175427484bca1b3125c30e50d783ba04da866c1dd0661432e21e851a9a7313241fe4cf59a8e34e40b28cc499c70aa436987770c1133666718cf5057a3362863c29b055142e6170806700d242e26a2c2f30ccd3366033806919b233d2678c76d0d9a42ca671c06b19c633c40b281671a8933c6671806700d633040b18cf0a17f02b4055806d0612005a85ec5770c0d42e626381d9030d425622884629fe7118c6f4c2a91b3b1b4c3974d35803600941024d2b80ce01ac12a4cd99a6a0abc6958d9d02d233626f3c0ab0046045a69ac06700d2379c69a816919c134de60e825499c7019c035806919c637a40b48d369a93006c012820899eb019c0348ce799ce42546a4816719e937b67f9878499cf339c6f64d3b8da634ea85bc44b07f942c626784a2a153074419550a780ce01a426381d3030d42860b4816319d5426605680a30529425e31b83309a771ddc3034ce79a7605a4673509582c60594663508d82ce33ea0fac1f503ee178a33ec06304b619f2843c1e9043142167cb82e30115420e2749079814a112283bc0db089141c602a81e30c9541be2a383829ea3038c81a4e419ea213bc27a8e409ea33d442798e3ea0db0334121808ca0d317cc31f506581ae41860d380b6a0bb06a405b505988520e3a82bc26f0529414620d8446a09f34540198d78a09b429c3b546638cc61dca822d0d10945410606c80cb199d375e6ea8dd70a8636a281fc49f07a119c6039867117cd1a7e34f866f00e528f601d8a3ca07b01ac13c80b6a073037c0718cb8a06f03d4807503580a640e2817c051005d40b605480a70b3d407612d81e5045d404e20a854106fd403605a80a904323fbe00f805a9fd306ac07781168533064481e811285270a6405382929fc33fbc3764fdb8992021c0c549a58aee26927e4cfc906613f3624b862098ab0b9c62a4fc99782146a7e3c44f08f2118a7dcc44f1f713f0685a8fbf89f23eee3a587869f7311e485a84631f6b1ca43c24fab892e131c28a4fa38c8a18e27d0c279060d3e7e067844886df0adc30e436786ce00841b74f97819e02327c8c04b07de3e3619e8368996b18642e985369963133c27c44a989aa12a2656c44f0e4e1182653c2eb0585328e0a78188993f191c2884c9985360bbc159433f8bba14dc29a8051067e0da264bc47d1902118a64ac1d9065532462618c88991f1c9c2688c8d8e9a13da644c14f096d3216293802e894b133c2524c818e5a1dd43044c7f8bd6182263ec279060931e63b6860898db179c31c4c6b8a4e14940174c67890e118c23080fb069e062c20081b9085e13f2631c5d30a75318616d863883af0c7418841c983ae072405b4c5f820205b2162c29d058931760f582388b3b10ac2ce4c5b80c2017c0dd816a98ab06e41954c4b8ede1822622c451094d30f613c82cb214130ee00e820483ab13240ea82e1016e019c0c34c37898212ea61ac33b075a0e225d5cbab037930c6025808a985f0f8c1f3833d1f7930ae335870296d706a406c8b6a984b014c238875f1faa0452611c03300a602ec60f823b17fa19a260fc16900e50be612f830d05f130762f382088ca302f401b86509837131c0c54c19897e13140ac801d0115305e01f808a982b09d4609c41f0b39146624a85138a3218bc2894c0d8e9218840ef4c0b81a630260228faa980f0674157810e9023098c0f38810980302fc01b807497ff010c1e5805a97f7029414a44e3893a138a5fac41d09d1157601580eb01da0e442adc55b0aba178a5f9c347068a178a38bc06304ca1c5a5f6c273062e2f8a5f5c41d078e112a5f4c24b02fe41ca250c45109412f8e06d829697b710243884bd7836202da148c31705212f5618f8638979f40041874bcb97fa41325e4c3cb026d2f1e1398296978b0bf405b4bc184e606d463f4bbf836a2e9a5dec4f508692ede19a837c976b039c08b46c383621b0a5d9c02b07112eb60df8bab80e619ac3584a3f885628fa5d4c42707212e9e1408fc6973b109c1c74b9b8d0e19b25ccc68502092e4e19d8b8b884e0e2215fc29d057d2e2605380a505fd2e1e06a8fba970b00b41044b7d88360e225b6c2a70d9a1bac1874b6389ea06fa5adc11116a73f4c00c424d849a) (q (ReplayFast.packedGroup 6 0x3d12920c1bb21dd48fe2408ae88cc31984303523d889a182a5b6c2ef16d9489e1419226a32b465429d523b82f609527c9c6251f2531e614d85c518f148e626a8b0ea3c306ec8f052378b8e172c2b04de99bd211a291ac221197d1cfe00f873ea467134431e51e388f6113c8f152318422153239dc73b0ed5479e24491e6990b14f429b8365190947fe8ff8af48e6744a48fd44618e961ccc39685f5089e1344230522f85ba13041ed814f220a12dc2ee85e10eb60b4429d83ef030e073c87c522d8bbe1d6a915d1bb1f8d48a622791e3218d450623e8489153d3e0e8a08f82839f01f40e78186a44f06e418a51a785360a9a882c4c305ba469a1a4c34922093e8e16c8fa2991311f42438b0e847b3224036823d05ba053c0c380b501663fc40e88306a44b121c911c10123cd4886024808a9173120445c521f8506093a90ec48723cf16ec8f351e185de4782296c34b0a59486e20c83e08e9f13443a751fda3fa2cd290cc34308420f823c0c7810f11485e23e88c6a2830a6c8a04c618c4a318290ac0a907cd484e1f38419080148460598306a41f00ac1f3520d89a22c22625c5eb1895482e16f8fa28ad315a429e520984de08fa903c029005608fc05a83e6a3ef02c405991f6991b4324646520581aa016a155c29b0555480e1af8bc2a40317943218638a3ff120457251fd88f22c6a8fdc5f705de18fa8fcc0fb02720622633c4c90eda1dd4393874b18cd402e860900b0c9907de0fb81eb0a6d47de11f802d07cd47d62b7912f237346e43c251f388fa2c4a8f8c5750c0947be1af87e8a3db0d3c29a51eb835603bc0ac51e985de25728f3c6091c831db436687271c8147962e18462a3c7367423140d981b2112a8f0c6cf218d477e21e8510a3bb15f429191da8cc715f4331512f8be644ba8edc5ff0ac147662c88a80a3af164458041cb83960adc19551d589320f328e9c48109162a3a230c46108e60e5427b51d19676133c59751cf899e3a0a8e6c4d51dd946fe22791bea397008410451c98b8e18e264bc44f192d471e2438468a38b0a3c12b4fa38bca3e8a7e0c4d108f20bac0dd8fc0a38715ac2b185810711470621e84930a2146fe0808c96a37b0d7c29d4c978bde325a8a8d1511f0546ee39786d3218d35ee1b282030a7535de6b88d7b0c7635da8dcc76f0c9946ae2fb82ef235541a62c89068a36f068c05b51b586ca1002844c2eb211146ce1378296a36313444c951af876615ac2c251ad81d2042a552c485090e11e455251ab842246228d4d1ab09de13d45f04f4d85ce0cb2720c4630b860aa26a8c4771e9a13bc27a8e4108be35427a6d1a91e9a13c471e51ab97ba13cc65251a988be364c2788d4c975b02ec5d6471783321c5a60fc0c1183d458e05d91628a9317cc2a4511b866e446a338c0bd0ce1420e20e9082984b067c612455d885215725d3c067174d459e0709166a34300d403a5109833644227d5c1d31f5541be20a906ea31f02fc039506584e6419260cc4c7183112a622984a88ee309943b8476384ce1d8a3afc0570ebd45ae31084e0a28f130c8d441f383e6086a888c405231d139e0d784e6a10b06bc2875081806645aa5e1c4c9228d2eee1779002977306d43be4bb1819e421211dc05304752ebe06990808eaf190c3ab415b80c2188c0328bbb1fba2ee40318bb102b62ebc8888bc30bb217448d051a58c4618940ae802b208e02cc1f381ad002d356601f8d58a17f189485f4c89a34a46ac046423d87c60f840168349191208f28d5c01f004208e405a83e0a353053c25c51a7829e12dc2f08fd8858b018403182c4a34b029c0548239005a0f828d1c42b04f602da8d0c5470ad6217a8cfc427186905b60b68101107946760ec90faa33709c410e519980520074104510183d2086a1c0c33507012d862128b60946710ac519508d83ce44026f9c04d021533b6676908d1be515c62b88575167d2ade2c88ab6a32f034c14b51959fb209043ad4ab58af215dc55a4ab1956a15bc5584ba781922e9a8c9c03f0792356260bc0c9182d4646295802ea03717ac80d863ca31f0cdc1e8518d86120c1c16c8fd8a22f154488b47f983e21fe28c5c03d07460d4a273c4230962139a2cdc1b1060d16662cc80b50b3546262c8863f0f0a1b643a882b10b82152a8c3c4c9031546160b8808aa30711442304f898c7a3e2430451638066458a8c0c50509c5143e25881588a17112c285850ea2ff06440609034a2fb081429d517b8bca126a287c50f0c7119f65f3907f0cf92eae0b480bb175545de2f38fd699db05a40b18cec89fb0c5427e874b0de145ce0cf916f88e204428b6c3e906d145ae0b480bb00e5459e019816702094596343869ca2c705a45d64b9b806602ec5cd46638a4614d22dcc6630b712f5626e86e70d2d0c8e1918bd48a9316442a443198632182a8b0c59105de41a28aec2dd02b145662f78608a2af181c80582a8a09b4134326431f863e2f8a8aac1910385454e69d90c6a2a31db436690c69bdf1c1c82f8fd320ce00340884cf78a4614da2b4c58d0b16148c29d445780c2115a2b2c5690ba615925cdc169173533a66748def02ce33da674c16902c633a28a4c5eb0c790a6615782690531451e0438400a28b0b74182514386720f427a8c1971ea145063b6913f8d9a0a9a5cdc07317360412892c2dd224917e622785f8a273) (ReplayFast.packedGroup 6 0x61c0c580690d7a03a45a6804f002e4a4e19e802ea52304440068710a51f037c088427984f208fa35ec02d0052188c80786bd01664a3689d80168d9f1b3c1534c998bee32627a8c4711ea1490e175831093a3130c4e84fcf9dd63c5c31d8f1a93a3116c0a689d10eb612ea4e8c4c3248612dc1f0814d1f9d05260a484b6937b26f44e849ab85d626aa7c4c2eb1375224e9468f108097012c44945a3814e02a42d14b8f883a1112300c5eb0c0128962f58f8893a3289417989d085870bac3208b8f05854a3678a863b1dd14a2e0a481c703094a260c58189038e403a943c12d03014a160438d38a1cb0bac872528383a6144a50bceeb1d7a0c3471449c3942e0bcc4e149bd85de0bac4de52818db21e1293fc4c7240149f607580ed0bc549ae24c8618a4cb13241ff5243898612d2678ccf10c9948be144912ca45b0bac83451b988b612da8a4c1b5060d30be8dc9148978b0bec5e2428b851619f21ecc3fd185e0f6435f5215829e12ea8e9cebd1e1e16bc78d51c7814e02941834fc5884a3f128dac273060d4646177830e88eb17d423a863ca313449c31f517d8bfe190c24991478b021862822c5f509aa114c822863ca197190c24990ca86df190c24b836ea18710f4440443f887e10e405b45298a52464223ad0c308e945062e184a2989742d46258784a1eb17bc2f889f08ea70a6c2fb8752a1631fd421a4ffd8dea19a233ec25b0cf931e62f88c789fe317d422984d5208a1902041c083230d3f1603680b69f7f04e40c24fa19f7e19027c5c5f50bee23e27bdcbbb1ffa469a03ec07d12913a467f082a89ccf08442a54e3797e60e423bec53500a20812300cf8b0c11155e21183e288cb10641f143658d0a1c0a19fc485191e3f9a18dc499056e1d220e7c4d1225d01f603e81cf0c8a495c493423d809606220e7c2dd0aae0cfc261814f047a0c6c1b286130bc212ec03681ce867f155c4a2833f124e01f42ff852305ba132429791ef06ca14dc29a90b7028e0d7471b846503d21df42b1433f924e0d9409c892f127a133c30090d1067d338e93d84ba991b49c4309cfd91f420b422abc92700fa0a4c2c1894524ae184c30a892f122e247c24282891d790cfe19f85f71776476431e433fa25e283a152c5911d85073e0e782a5067d0d9626482dd245a0d7c1b290b70aad24461448910990335641fe4c37815213a23adc42307c108f60a784c3047a12e219fd0f5067e12ea152c75b245a0a8c15290f095f307ac9354aeb8c962a9637b835280fb01f44934a938be232048c1444d889a18223fcc01f005a0da23adc1cf0eb614da300c4512161155e16e81cf0a6a14dc1ae8fe31c6d153e2648083236914be264802101060d949094465a04a081415182ce864717dc8c441d5853617c415841cf8bbe149c921407d85ba01f40a781cf0636132427480af07b6109c21581d5186e0d741af83650baa17742f0845b005e3f643fc81f70ad6162a18dc0ab1fe1075620e83db07f1073e917914680fb32340e7927f00fa074418d8069015602b405781d486370d941af835d24e238dc0148c8522fa48545ab41cf89c232341af832509360d941ae925709920b742f386250a66073c324899f24f2399c78b831b064611948a08edd04423a4217ec4e11e2d073e646835f064a0d941ae925705ba49fc03e8fc503a2073c18d8465250217a417e446580d249d2192ca93154a474c57542fd80fa03ec646834f05fa253c304876d0e4e471c49742fd80fa03ec646834f129e18243b6872715ee11942e18ce2839f0d941ae82dd039e0bf493e8e3685fb0a947e7832505f60bf416481d4839f14cc297836506be0a8c93286010aae07e40e7832598160c9a0e7c4c905ba0b2c0e7805a80fb32341ae836505ba1324937807d064a49fc92b854f06360b3c2ef82a3040a14da2a7c4c905ba2be2192c1f71c6d08de7b88e4f09e63dea03ec2dd099249bc93f84e1191a0d941af835d24ae14bc2999283064a0c6c0c2818b2282051c03e8f9107e64a042eb86010a9e155421682371c6d4a0e64682dd099249fc57cc35f09362be2940ce370052117493251418ff22abe93882ce846f07e411b80b695272a4c8a08aae95f307440c28fe9026d2a4e5718af909062a4a93fc64924ad49f60348025248545f626482dd0eb605dc80a83fc955f2abc23d8b14991b32348be91ef0c021324909927d00ce020c9328e3695d72bac23f8a9aa4fb0b742ee85e108ba14ec0a5875a991b32348bec02d004214948be4c8d899235649094c2998521334646527b884613a293cc4d1099e262a93bc57512e549d616882d300d649c279ac06900d60b4a71bc2dd24e200bc0a592429c6738cc79a84f51c6d38ce27884ef1c6549ce71a8f3309e63ce2938c2a3054a00ba937c06900ce0622936c5f10bde2712909d21307fd49ae1378238a4d3041481381bea4cf0cf41f052658bce189415185270bc5498e2668c8d1f0149862be861ea4bf1344240877b22914976894863ea45b14d4916853ca4b7159c2b1925988520e227f8c0b1036a3fc292bc5e71f2549568fd82ef2251494e2688481203549460f78204a49f04e4253524d89321d92925c4d109ed1d3e23c874ea49324bc243922310e9491e08090c7140d08f62619105245e08f2922c33d07c94836267920ca4873f64168827904713d161d383a5073e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c26a8e828f8702bc05680ab00da019c035802500d218bc318864304a613a42cf84b923ba086417587c70f96473c3e147cd8ada1f5440a47b98ada1f543e687b90ff91f56035806905a64d9c31887ea8f731f342b687d50f711fae051801b004a016c24c820519691f563f582a10146019c035825104a61f540fd8b570c620a9c93586cb0bd217fc36a82f32596207a3f9c7cd0fe6208a3e6c06700d61f3416f82528fe71fec2f3856d0616203440b82e90fe5203605580af014602b486f90bf00d601a416b9367057217842eb925126691fce18580ab015e028c05690df0ada1fc443082b9267d1fc605180ab015e02b486f859f0ac91e9e033806903021e9c407932d0fe51e96033806903021fc43d28cd91019436e05780ab00da01a486d92fb0c3218bc94c50db80da01a42ea90db097e12ea9b7c165037d068602b80bf03414db682f837ea6d71c2c99d5369815e02ac274536780d601a416d82d2a1c70b64169475f8ebe438c8845365815e02ac2755363852e09429aec0af015a167a9a6c2db269a08d4557534d805e055493a534b819a022a8c4c2eb2312490a14fc29f01fa0aa2937c24320e53f0e31a806b00ce094c3e64ae3a6ba179c2f28b1b15c6121c9a64d3b89623f0a5e8d1350ac52b8e57181d324de4d725c2c5f11a76469a028c051170a0daa571d34b08ee18cc316935d08be2f449b18c5718f6048480a8ba50a363284961819109ea40ec3598ae316c54d8e9a5935d08be2f4423b86330c5a4d7c1e283c9188e31cc28d812109ea2e549618191131a4d8681d81010d662d8a9afc5e70bca16325f2c16910e12f4623b86330c5a17945f28bd1078a405428d8324a6bb179c572535b8bce010c10481eb040e18d46ac86e504a54d66380873495eb179c57a535783b214529a9c66b21012f6623b91a926a62f629aac7010ded4d4e27884f519394d461f98c30a27302fc89c92eaa69f0674947534d8bce2c3a937c5e7269a263a420c1b50a29075e2f881d69063011441847ad81f618cc31a85e524de1eb4420534d820223229a5c5e70bca15dc58d52e380764b8a571c98d02022b8a9a4c46f08da321a733c5fb1ccd487e07490849e830ba47a0830f0456487a9a3c23505a94a7e0d7929ea59708449655345805a009400f82dd155d49a606f819124d14d0e25f84c702b14d0631b8252a55f00fc957509fa51a0cf400b4a93890e2a4a6a9c42b213d33969a08d5319c94d060b48ce499c305a40b18ce0a67f3b9c2a28e6e9443288417989cca67b11bc961533b8326030c33f533984f608fa963c5fb04224b1a99bc41b071d4cd699a8e631d82088473e5335a66a089c1118e6aa66b395c1128e54a24f449c8774d4b9a96332a999cb7d1a9f008402d4d4199a235040b28d4e9a97352c0b28d3c99cb33cc0b18ce4a66300ac08b532f872e117c4554d5382ce37aa6a1cd5319aa05946a14b3f8aee2cfa6fac16902ce37d2996c2f319cd49460219250967f15cc59f50dfa1be02da995c0e302214ca61708186a64f108c887532583e2154c10c5323893a0562815c25f20554c861578112a63f09a4388531d867210341bf531b814a02cc2235319836643fa98bc2a10581457e0c8915f021d4c5680a851aa6271bfc3395311808614d4104530f81aa0f242258d59088610641ff530d8c86146a5b1c0c316c549ce7199272a617222410888dca613148c2be8536a60f07c413b82168d8b034c362530188420d0c1c8484f81b6213a894d069051244a27d3c275222a3e9a5dec39b17792d4e19e875a856b0ad4980805316a54c1613f821c978b0b6425b84bb08460cf45e292749897120462553038bba12dc25d834b0eb54c0615882b5033a04423a2c4dd0282416c3a24d458b2215bc6a252ff85be0ca297ec49525053e7e1f58f9ea5f7190c249861898ff11f49628c7ea5f349d4077802ea5ef151c2a18f049bdb17dc6f69002a5eb068c0ab4019866e00f400c52f3872200b410d52f1833e11b494752ef88264472976c40708de4472975c40d06720df2974c0e1031e0502973c0ef21094b96045802107c129b60cf8a6ca5c70cd41cb92e188be0d425c7c3c701aa14145c752d1a5a21baa96fce79055e3baa96ec4150706037c0ce87071fa6044296dc14f0bc20b4296cd12724854b5e77885471dcd4b560a792d385ba0b42968c6dd25994b3e08090c681cb039406f8462a59b0a7416052cb85420ac2964c13921554b1e15082e905614b16656876c839719140e551c1898a470260fc033183d49960439264a19713148655215898648528cec64723392e9e0da8ba6a34302f48d04fab8c863eaa8dcc4c323711af631286bc8533015414c502980a640a26f7c0531bdd4b0e0c8928ea00b010c80252c1851e0a3405b52bf8dd6431295ecd5904a14aee08090c083af075c3034e919d22490a95cc1bb09f14ade2679002a38b01ec8e252b580ce01b41ff52b380d201b425d52b18baa175c07c52af81920232956c2e103b2306a1f2c3e5002d4aae29382010a6d4aa60fb823ea54f069c0c052a5834e184a94dc29d25354a8e318818aa5433b9477c863b1df94a4e0369292a53f06d4168529d85de0bac478529b85d60b028dcc14d23712f7e31c8bdf030d4a6627484b8a52f014429a518f806e463a3bec5df03da1df294ac1ad201d30ee0148c3a969b) (ReplayFast.packedGroup 6 0xe4c1e383b5077e33446658cc90a8a0e04235846f0b16334a0f1c225197d072e6a58cbb03e232fc5a38b4503c6330c12e80c10395078e1e480b3014a02c414a8be308961a4498d41cb879207c465f831f19a6078c9be8061001a32e40d581ad196e331c9bf82af03950c7e18f858b836632da18fc1af197206d466381f1197e0abc33c81cb8d26072a0f1c41326ba332a0e5c1f1197e1b1c65e81e3079202c410a82210a7e3314661831f17c6072c2c5537d83e232fc02a818d0cf63f4c57a8cb726fa334c0da81af198e19e465c537d9a9632ec0f88cbf26fe40e40d68cc726fa0a629bfc18d02224df62368cf4a6bb105c2078cd7199a0d0c88b529d83ea08fa8e7c2af198d45be9808ccca14f0304427cd4b1975157e0c681b1035a06d465b903922de334a0f8c1f1239d14e634b870b070507c60588217005a007c10e80a500b607c494e855f076a33549b28cd683e3437466580b1042e007c052805b0726087429f818d19ae07c420a8cc7198a04d4668846f07061c1c7e98111207218ec0d78cd28a57090414a4291804e02dc139935c83e307a413e852b005a009400f8d4b00b607c46658559214e0e1c1d88cd517ae14e409b884f052242fa0f8c01f00b60e4c0f88cc119ae099c014853f082a4df41c1937f26f632da9bfcd4b197609f408681911bde03040618cc3199e0f1c5f18317026d4df6014937b196e11bc67a537b8362045a9bcc19d23854dde2029375866e0f4a9b9c33906fd4dc69ae8cd69f3b0ed46a78f9ca6cb16ac667535d8b5a330a9a4c22319794cfe19b918a84ef4cb466782771982018c1388cc304fe335c02982590e221abc05a80b10c76334c27484ed0a1232ec18681c2a65b09c4661827f1d213a560ce8053055e003c83390910d76004c10a400f801a003c74a532784b209c41398cbf198e079c1579107842a1a4c88353259bce333a990c5ab19a94b2e18b8bb89f5303546674cd981aa333c0698cc30776433a5f6d0151992035402d8b5719b232f4665822115423314661870717da3f4c9908cc699b3010c65e82211986331406981311976088c66a802119b23e646674cd99f523362948c7210e3a40ec9484fa9880a019406183bb1812016c6648021222e335c94e8cbf00aa09ac66281350242334465b84f5074206447d4529d87761564806838aa533006c03680a3004e333466a805b0792333c1dd8b35199549ae06980b6a4a3064c12f8710a387018c1329066a29f09741318cc3229e3302817c3431f310d061a0902ea19f16dc66a4b35966a470c6614b35966a034c67a80c300ae101403284f5177a1c7439187110d02096486781c2a3872cd48e151cf95ea32da8e1d0eb00ae019420280c30e221c7467680c3080a2ef4668512789c64442875c25904b609741308cc1197e4c9466b50e9873633d286fc37f0a8a3352869c191022e32da427c01f03e207a412880d300b6330401690a721d2213c6688ccf198a04c40908cbb196e13d4029819121a632ec0618cd506160c6c0e186af062e32ec0618063198e099459f855f0e22436e2058cd6a1a707c40f486c504a142fe65e8227198542de0168388a14f0ee4809c3890152016a748c5af19ad3a0e2d78cce9bcf16dc6614d4b8262331239fc73f00b535061d887c2966b06440c78b35196d347636385ad19a9341e112822119aa32f42d786c7199d33d66688ced826a3312672c4b11fb933663828ccc977716dc6674b97895a11725bbc2dd230d2cd67f48cb895eb04846624aa18a8e0cd420a838480f70b8c03d818a9443339467a4a1f9442272c1798a1e94430bbc17589b6943b288417782eb1371240694e88f305e624024dac9c905e628723f5c2db0fd50526261814893570cd480946658bce1992432c19108de044a430c0df205121762378ae29047011c085481f809e042a40bc5e70bca205c57a847d1669205e2f385e508f2120457f481588de11ac5d0480f88da2b8a406cb9719062ddc9a48ae28ffb11f455047fba06a37bc3f9c01506f91fc624b86188fd70b540d682ce8fab073428a477d8efa081a3e8c2eb05de26d23e6c0f502ad1f2e17789aa827f038c33686690cde40ec1eb86811012434c09f47c781a61f0e022805a89570e8c7ac43ed87da12ac99347b9803e00b41b547a585ba429c03e4791889e11f4231475d99da3502013c577004d049e8938bba804f009c43240ab815e02ac03680692531009e3c880af004e049c1c8430580ce01ac3188254824f02bc0138791071215b418d875d0bfe1ee405780ad0156028c0368067004601a42b684990c32187c9ae830509d218bc3188de70972437c2b18523024e4a240ef87a4824f019c011801b00d2042c09381868ebb4d743c8856d0f8602bc013863109321d723e1c5ff015e02b4013806b004a01a47ec85df042e470a3dcc791015e009c432838922fa0e423d9c5d70bbe15823d3c29d1d211e6e85b835f25691e462b687f10f2202b4051801b00b60a5c2b6831b21d51e462b6879b0f211e7e6748d4a8f3702b405580a30036016c183831b10c91e4642e87f30f7215b43e682eb00ce01ac3cd87b304a2094c3e881fb05c60a7484486cf0f2205949ae8d070b5a34723cdc7d50f860bac6f380af015a02ac0518067003601a402d90df0932436c30c8fb726ba4d942ff81310256060466c87a70f36)) (q (ReplayFast.packedGroup 6 0x334c6128ccc81f303e4014821a81f300a41ea80f8821f0c2c5dc40f9998e03e466a8553021d0e1e57a8cb700c2065c06e809f2051043e07b8ccb19ae105457a8cb7032e0184029809f01ba00ac014801322d2330c8538217260e3fec05a8cc120b60af40a2849d07ce333488484eb19a503e657a80f7027215b407c827f06d903e695887b30ac2177407c40f781ee2bd465b8029021e331c1578cbf0ab6085c1da932d199d043e2ad810f0046004c1c383bb19b2335405b828104e64dc22adc02b003a404a1d9c0a907110a4657a8cb70046004c148410f8056043c1c842919782036c6639135055e32fa087caf5196e027c06e8403084e108420d8cd3199a333c0cf80650d2240d457a8cb7084e334c015846d0cf20e3207bc0f7084e334c57a8cb70806067c20d8ccf0d22037404f8421199a019481440f780560e2407b86970e4a0e4c6a583b507620ee465d8ccf19a213d48698a3f19861dc485190da81ef2bd465b802b00262d1c5a28a23198e043c04e8191032e32ec65c80f501ee0e44603855b199e410466b83b305223352603c771198600ac5a38b450722156c748410f95ea32dc06e810e94472bd465b80dd033a043a3b8caf5196e014c04f80dd0056288c13a827104e609bc66b8cbf198e33040ce80630ee2419c3488ccf07120ecc66a8543211a196c34a8c068d271a4c8464a238046004c93547718d76288c84646a18d4241fc0f38770a31712741f38ccca29f12741f34fa99f5202da86fc023002602e434880b7083e333a135c23f223e08e204fc2590052085c12c8023002632fc12e8cc324d632fc1348cc704b2004c184826b19ae1094666842919960ce42158cd3229e333c1318cc104ba330c1348cc7013e037415d82cb1972127c884869d0d46417c2e491111992302c87490dea29f09ac66b8013083e453a883c26b08e2151c883516f881609b48334de78b2213cc0dc84cb1996101c21785ab19aa0f2c668851308d6165c4228de6a05733246658335080e015c03683930d22004c211902b19ae352c65d80d324d644d48a58273197e3304663854703264db48e1502b8026108c5b0c27524d528fe3858cc9072613d4348916f1996015c2038335223a16bc1bf846b19ae14fc6698b61147e3304663806303260c34815516f8b6e16bc66a8cd722bf154498050d38d2233342028434a14710a4009827524d6006c0138baf19a94126069904897db352c65d83c901b6004c94c906f19ae016c01090a3197e2fb45be8cca97db352c65d882519a6065457a8cb708e22fb2851c0db07921cfa837c2752145418e1108225197a1b1c66a50399a0e330a6f3c69100ae352c6058cbb199206541ca90629a9f099c117482599ea035420e8013104a335401380b71bce40e413f8d4ea073330c66a85ad19ad379e20e80d50026335401391351a9f072c65f482581aa10741c08ccb1a9632ec009882519864a6405b9135178209d465f8cc719ae064c57a8cb708de2fb2412d0150d8e035420e83811996004c6648335072e2094666806d016e33148758d4b1976030465e8121196e06442378ced082a335c13f923499db37bc1be48258702332c664839721d6352c65d80c100ca10346628121196e064423787fa87032e2c010838119aa2e1c2c5c021175e330c8758d4b197603041a18ccd00ca0cec664802b0026333c1fd840519da334427a83a1086a209438e90d30e210e065c58343199a0cec66483330702333c2028ced199e0e8c3488d4b1976334427a84350e421bec8c58cbd0dca379a1c0cb8b01aa353a0f8c01304b209849358cc28397088c1128cbd0dca330a04cc65b2119004e00983930396333c0528cc5026a33443e183a11991004e0e58ccf0026101466683811996026466881a587721c1204cc1f1197e072c66780130812334c0da8cc7036632dc15781a9197606bc81c869109ea41bc8af40138396333c348818d034a32ec0098cc7036206b40da8cb72072334c2798ced19a211b42af81108027072c66786910b1602640d28cbb03e232fc02a818d04d219ec3408013196e06cc66984f3038641be05280b106160c3414b8cc2802707c465f80550396333c3488099031a09a483386bb055e085400990288133072c66786910702332c0f88cbf016601940308099199a32e41a181ab035a06bc65b8cc719a63a5423683890cf30ee466841a58396333c34881f1197e06340d281a3034e19e465b46918186213a2c5c53f0702332c0e58ccf1a9632ec34883bb07620ee466a8cc919a213d42c5838119964c040e58ccf03e232fc02a818d0162333419b84350e421c7437d87112316098c12e8cbd1982330c0f5824104711a461c08ccb01660e3a2c5c06522dd0e061c08cb70b16048c34849b1872a2eda348c1cb199e0e0465b81a5197606cc66984f319a2144c1cd846b153d162e0e58ccf080e0e0465b81ab197201840c681f1197e01540d28cbb018606c4663826920ce417c0d98cd3016602c41c9858b19a211ac1c1906f0a7e168466b4679998e32e481c8269055e0184814458b87260f2c1e18cd5136233221c0ccf5109e072c667839b080e030c27a83810abf1a5c18fc7250869072e0f88cbf014a352c65d81cb19aa088c6628cbd026a2d5c0908cd1076a0c7c65b8ccb0e0e3f4c1c0c1f1197e21942af91ce863f072c66a81f1197e) (ReplayFast.packedGroup 6 0x18bc951437f835a4a9a1a3c3eb1f2e008490d434181862f6a066c00f019a090c82b41f1814e085a0f1c1e90681072e1c9870481bb14147d94013a60e057c12a400f83c614fc1c2800f06fe330a007c385001e335c06e8cd5004e004c0f88ccf083e072a0f8c0dd219d078e06e8cd5068e078c66580dd19aa07c465f854506fe0894661437f83c6332c0078cd701ba33540138d4b1976004c04c827504ee0a5c66780b7199a0c2c3488407073a10ac19c8cd306fe065427987070d02070a1c2c0dd19aa0d1e06980d52649078e06e8cd5001e335c8518cc303c603545dd41e3801e335c8518cc30852037466a80270026072e05b827f03c5003e06e8cd5001e14fc2a08ccb26ca045606a8f9c801f037466a800f197e4d240e58ccf022a332c20a80dd19aa40546648399066a0dfc384865b001e32fc1a38d1d19862bd46628cb7055e331c1399048868f035406e8cd5211a08941118cc1198632f4148c26f0a55003e00781f181ba33548cd9101217d003e08a8ccb082a037466a81cb199e40546648399066a0dfc82f80570b1e352c65d800f002615940f88117196e057c983901f0322330c6608cc7214e470a0f8c58f01ba04542b2930703e10856130906683e3037466a81cb199e405465e8115199610546648399066a0dfc381907b198207946a74115822a106c66781cb81ba4c8208ac0dd19aa009c0078115198608941138cbf197a010c0f4802f06760d1c988411581ba335401381f11a9632ec00980d3229649ac89a8cc104e632fc03181e715ea331c02a81cb196e064c1da82af199e085434886bb22dd037606e838519ae045466583bb0b16445a08ac291198643ac57a8cb701ba333c6a58cbb0d2233d4008c40703220e6c237811500221fea1c2c291198603747414115873604521c0c3bb0ab20be6806838e8523352c65d929905f2335c1488cc485f303746678d4b1976004c851827719962cd466642919a9632ec94c8291181603746678d4b19760eec6658de7166a334c8158ccc8523302c6648af5196e04d4668829108de11b4665838119a50a4606e8ccf19a20e846a58cbb09ea102c3488af5196e064454f85130702332c59a833519da333421181f081bb03745f68cc281bb03741e480d52665037687590a70ada037466b83c915ea32dc6a58cbb104a334c20b819119962e1c238801f008a37bc6648aa1066a32fc88c838484ef10945b04115832211bc67640f9880e0e5448240f7882a0e5c19a8cec81bb035406e8cc319aa107c00980f720c632fa07bc27f0aa61cf206ecbed19a9027e22384c50895026606d906e801f00ac07b8ccb01f232e400784030826103433a8cd2801f213c04c811519ae0e1c0078cd305f219fc57a8cb7013e03740c89034822b003c669809905f219fc57a8cb7013e03740118013022a330c13b8cbb032249ac2118ccd00ca40d213bc099001e334c08a8cc30cfe2bd465b8277197e0be404f80f71996151c33c411584ee341c65f40998cfe09dc65f80f719962bd465b809f01321a4c66b85471d2a331c1399038813302d433f8277197e003c66980f719962bd465b80dd01261a448538ccf19860a4413a826f022a335c66086950a8e0262349c67f04ee32fc57a8cb7013e0374140827b198e33040ce82af22e119fe57a8cb7198a03dc665846f026a33421b6c42306d919d6666836d89620f9a13bcaf5196e0db41388cc3214e09f4663819d04ed156e2118d3a85f3008c00980b90d2202dc20e8cce801f00a40078cbf07aa331c0078cbf22d2330c8538af5196e067c0148277042d003e57a8cb7001e0abc3498cc6801f0be466180f7199619d466b85470cfe2bd465b819f08e2027c06e855b001e4242349c2f9198603dc665867519ae151c33f9049198919fe07b8ccb15ea32dc06e826f04e6330466382af0d2629b233cce95198e331418b8a288ceb0be46618af5196e067c07b8ccb08e2027c06e827521be40d41c3c0f9197200ac014806300ca33041c38ccc85f32bd465b819f01ee332c238809f01ba429c6a58cbb1a0e335c81a802900c6330499c80f9197203dc6658af5196e037415d82cb198e0abc536867505f10e1e212823f02aa0f9a0a2c4131ea103e607c8cc700461ae466181450026429c33f867919ae04e4015801d221a1a8207cc6b9198603e465f8af5196e0abc1c346b98cf2335c07c8cbf15ea32dc0cb806101ee332c04f80dd0046004c13a90df0cfe02dc06d8ccf080e33147a8902919a60abc9658cc68cff19e466b8af5196e065c03080f71996014c04f8403084a10ac20f867f199a334c667870b067211c4874837c8d430c24938918c870f0514853838701ee332c01180130806101c7d44145a14e19e466b80f9197e2bd465b819701ee332c06e802b016a0a0413d8cc719820abc15e86a1070e0514206918a8cf303e465f90390ebe02d407b8ccb01f232fc2a38af5196e065c06e801304de09cc6608cc703ce4c9c15e82af220e11bc3b1867919a6334435c869120b6333c8c081448ebf03dc66580f9197e151c57a8cb701ba008c009877101721a44853855b016e333c66182af083a10646638cc519a6333418b8a2b0ebd1dc607c8cbf20722bd465b80f9197e19e466282af2092331a33cc0f7199610541c3455b81ee332c57a8cb701ba008c00980b90d2202dc667841d0832))) (q (q (ReplayFast.packedGroup 6 0x41a26a5c46b08da371269dc1af08464044015913a9a3b10948874cd38272334a683cbbb062133f66ce9094979f0ba45e792c699eb016c06980d51dad33be2f8915699db40549874cd981a22d5a66bcdf519fa058c677457f8afe33da66ace611d7a088473c4cd3a5a20c42668c2b9026d0c0e31b863108360c0a18ec311063a1932667cc1704a131f616d82df17e231f2666d0f522ad047e08f851492a3333c359487d92a221f408089ae912333344484ccfa0761f92666c2eb05e621fa63ecc7d04a1332e05d807499930ba498b4cc78376490a662ccc51c3216b47264cc58b6e16ac70e4cc39dd23acc2d78ef0912f28bc967889684cb09a41328e68998307ec8444cbf82c6490a65ec0f126f532ee17990b490f7063c43d446188f61182008c0c3002132e62fa9232933700a44cd4cb785c247124c9c6251325319e206914297ab036c5f9428b8c8e0a2a39ec4c50e7926c620389b08e7f034c39f427780da09da5a6c06722792a9e20c8f9e93a3109488649ab88d64bba4d4c16325d1269e32191c08ee305bc3b849a3835640c2067c0cf26a1267e8d7858c933700744e849938c562d324c4c4c5218525fe261928a92e72a742688aa692d72f5494746df8e0a1b7c1fe4961840e08240f5934092bb442c8b2916691db032c8c2487b81764dba3f2c19726551f8e26283f88fab0e644d54751898a10f41af83f88e670f241e28bc28cff09f410e4667889e319a27ec1bb09f9136e2689130824f1344038405d80ba136c4b5405d80ba267c4c986670902049c4d4466780ba267c4c984d1024e26a44bf8cc12036075e2d3923c824f264c093897303ae0c6a2dcc52115d5136e26d805d2362267a26dd22f12b9124e2ff91dd224204f467b43478b5e38ba18ac5af06290a862c090e684273ecc20e80a509d1075e2c189a2824f01744cf82b7024e1e1c0e789a7198a439a093c05d133e11fc230898880e306ec093405d92ba017403889a903ae132c1b7922f12d5017610980711352075c26585e90bfe25744c989a7225e16443c2875100ba25cc1bc923080bb075c2658071135217fc4d3912f0f0a1d442c8859900ba264c4ae85e90426124c108854d1346160c6f2846f1ef9084e03889a9042601c44d4856d0af24bec4b940f383a6131c24b930c80bb075c0d9811701e6017426380711352075c0d9864305423fa45da81d30a36060435d841d068e12ec27542a180e232e202ec10d00ba25ac4ae80711352190c2f281d7099623b44bf84c518c2258415082e91bd9136632384c705c23f2433f40718aee01c21ecc4c71fe901c60eb84cb209a0b9c26d896105d625ac323805d03b20e1c17081d9098e075c26c88ed12fe188c146808707b201c40c3405d80ba136226dc1d70996413426d91e912d5128e2289095094615be07d8fbe89b7189426c41d792fe136c2d885a703ae190c4d4864712d647a433344db9346075c32189a90bd6191c4b584db23de269c2b78591051216e485e44db83ae190c4d485eb12e6262424491f10eee1bcc0eb864712d60a248c8895c89b332ec65b4439869e1fa2145c4c726ad084e2ff8573134d075e4c98cbf03ae125c65e89a883af266c39983010576471c4b591e912ba32ec4bf8cc3197e1f9428885150faa10e40dc906510f643e421f827d0426331c0eb89a8842725cc3f189a7266e16441bc8e8d1d4a3d9c769821309b2136c1454cc78bfe1864662c57d1345330e24a91de997f25fc65f89a9198349dc2b791ef134532fe4bf91c10af225ca399c99b12d647a44ae8cbf0b4a16cc3994cbf92ba32ec47689a30bce31844b082a1133625ac8f485f5197a26a424b8515037243bc8c486ed0dd2164436c8f87134e0acc2be8f3a997b266c4b591e912ba32f433387770b521bcc8c8499b8bea25fc65d81dd0a2a430c23b849712e626a48f8876b1f0e266c0978cbf1fb623b24cdc5f5197e19fc173864109aa266c3118cb6997f017465b4cbd8bea25fc65d8cbd0a2210f44b9848323e132f623b849523e225ca65dc4c512fd32e624b89a8996f268c8bb88ec90f7107c2ac405d90f61894311805d12c204ec4cd4c958b024932612c5911685301e26083dd06ba0ffa5f9c41f08952fb6983821d04fa0b3a5edce69057a39ba5ddd00105612d861779128968f00dc1a8931300e51b0602b86c0966b12048ac4a3385d642d2184c281036a28cc59a81b5050210ac275814f06112d160c881be966b061c99491449467130c2638a3295eb154c9824ab186be14f2160c6dd21924504160415782ae05740d784b4954310449ba4a6d97e60e2251fc029005a1fe4642836a9457191c87e4739891a1cd439c87010d660df404e8097037d288e20984f108d60df49ac848c938b2d8c8138a3c920b103c81f484f816641e2026c04d00920622412c5350a4a484a3d9c0e902b11dc607481a302b11d8e023808a8ebf43944e245718ae22ac239ec5c70ba23f5a360c9ab082a197234fc0370176059434f8140845315dc85e86c104511c2631784008d770b8c0c246b9a2ba0b3a350c41907d60f8a34ac06d08464172349c43d1f791a4631b832a8cff191c1708c948cf3354c105456f8ade269a32dc2dd0cb50ace159846d200519d60838fda8cb7324490a929f24f5162e0da84e88ab30a04830452b87de491210ac0c104290e1e170832c870b) (ReplayFast.packedGroup 6 0x18e27e4c21f210e093a58bcb1716623f1c57d4b23a4722c8a7dfc1370082481261bc0a5186d32b665687829f6712d431985e29f630cec92c4fa989d206bc25d4f9f849e3a541294f7989a224ca6fac01d010237d27bbc1b5016d3dd62158275016d15660ed85589ee342cc7f08bd29edb16c42d2925e944b13442408a249ed703ec863805c8ffb1ff454a4a9f898a146a4b9c973099e135454f4f6985c63d7604384c9030d3d5e0b190aa9db70a248c843878c8e07641c34a138c8e433226cc1d92172136414549bf89923b6a3e5c7cb137e1f2c1798a12894f094c0f78e9482d705ac2534f53814e3ec279cd00f26513cc68d390c703f603ec7ed92271d453b661718ed89dbf06ec7b24d5581664c6c6aa422b861e08ac14190f29db70b8c043926503120f3c9274ed9810e095276ac2df06612a7624f8a9c9da70b7496d921499470b746514ed18b5a0c3a766d105192208d40d04ec98596411a615c47118553abe06b91b29d5b0a6c07d91569d573c0473c85471e350716080922a838308442b983228127071404981c09d0f038c7434ea9880e0df2743c49d028137267a18e870a8a3cc22dec5bd227d116622c8dc899df0a6c6774ea385c6021c12b4e5185c649fa6ded2df1b79393e2ff861c8b73147c2dc4de388e2378a723c4591b8d08f6027823c9bf3160c29e4ddf8a4e07a429b4ddd899210026ecc04100b53756471922315f9372e6e5816702ca35326e5c00f02c633e26dac8d109aa231a6d9c7e3182d265603491b6931b49e44c689949a0b2ad462b40bd817a344c0628d04817b02f405f8eba9b4b34540b48e2c9adf18b431a83309a1f404c00f8d0e9acf394427a8f749a1f085c05a8388998b002c00b4b2d876240621d9c33b07620eca255c399095529ae7a98f61072a3dc209ec1e9008604f40f840f9866a03e49aa83528d731ae480747f580c601846fc45398a720442332c4150705197616d82ce8a632cb43474075880a10d43fa8074828b01840a2445988b211c42368f2a88b33cb42378f3882e711bc615413da20205cc09e436d88be288a0b9c173220108366dd820d1b590d5622f803b06a905ce0218172868f11ac6dc41a188b60682114c1d3098e1aea106c5af1b85068622c802e83070d1c70a41759e3616bc75e413d827a07a402182090a464c420b9c1e9206504f688081e91f3a0ec411483c303d20f1410b827f04b202d4058901f02be4c1c29f813d004e0e4c02186650a6243c45358561041a05cc2d587fb1e7a378c7578f631eda3b840ce805300c64dcc062865c82e70ec453587fb078a14c42b091dd06be0d6c80a909f078614fc1b68173182e16ac2db8ed51d9206846874173820e266c95884eb250633140b9817503a2060a0d0ced31b6a019419c819d03410db61d8836c8ff7101c20584051ead083611483c5041a04ac6b3420d878a0834958436d8b6e16ac6da80111da508a61e2813d078640540f4811d203e0484114815f042e0c9c13f836d198a330c1868ebb0b563b0a1b6c577150508a63b29100841b0e4c80a8229041a34c41d88d8b0786364423781e9260e057c10b901f1ac635ac12c827f1afe018c6cb819d082a1fec0608d4d026235d2114c13d045240541b681311acf07a409e901502be085c13f8f150b5a3aea1b6c1e902be085c13f8cc48453083409e83c3076240541c981e9260e057c10b910104b209fc29f82290b5a377c7558f731eba037c031846f22fe104c2068f771ed60cf41b642299b5e3b5c7668edb267a11bc751420d827a009c0f480431acd04f680a820d027a08a46ee4d6781de3e7a114d01502423c4a09ec13d02be359c1c983b1041a08a46b78ec10b5e3c826b7d1010a7e07a410b8259203e101c02b8131024236946ec8dcb00ca4dac9b94d6783d2010c10b80b5041229ae19e835f07c108a66ea81211e09083610683c3076240541c981e904524c1c0af8217203e440413f8a6b1c8e04c47824a6b8a7e014c75484071b66393c237838320be3ab46b38d6f14d6360a756d34f1c7204c47774e4f9c9e04c478c4db3880e1a5c81d870b1b6611bc1c14ea99b2a3dc479b8f7908de4b72751c4150a7136ce0298edf1d5a3cec535c0c526f108a61e183b1202a29ac0f4930702be085c80f825904fe08a46d985af1ef936ce061819100a613d40088ea31e5e3da4031830d0816412c8aa4a6b832208341e183b1202a07a46ca8f711eb6037c237930702be085c7548ed904b209fc03180c1206a10547bc42299f663b42106cfa9024a0f0c1d8901503d207ec106815f042e407c880811b04b209fc0958327192a08a46f28ddd0b5e36ca114cf0514d63ecc114846f1e313ece76c80111dbd29ae79b80111e7508a61868a6b24da08a27d4c125025638b27cfd0f104113e7602182089f2f2f8c05a80da9ecf03b46f94f518a3606a428846798cf2005a752cdf3103e14ea1fbc3f718613a56024820884c70de43cf422f83ce098c11746b98d720b5a615c9b118563002748c06b23453a3623687e4859306b416487cc93ab2754502837913e53a0e05280b30895263626a898c9c9b0b641674e4b9c9a392c277823683e307c402d4e4d89e208da717c1070301387679092f71cf9323664683009beb06040c584c3252937b67ea87e49bcf018c12d906681b7036c2254dc598ce453497547818f02)) (q (ReplayFast.packedGroup 6 0x266e62a8cb08e7701a403684b88c0b0b844e1451d85c61cea1b1d293204d0d6e564847d157d01d605f8074862328ec28d43058a760f1429b423da4fa3a920d0c1d9098e328c79c40ab93ce017414d85f1210e179c49380ab062232dc18290bd0eda08f47f581a10a76147455f85f1090e2ce459241a1957e02ac8438311124e179c02e8cb7047a3fac182829b090e0c442f890bd0eda32dc59284510b8a14740d04305957e15dc2f886050eda017414d83050a7614742e280ab08a22b2a182cabf069e02ac2bb85f10c0a1db43938fe523062b0a11ec5d90a7606866048536815701742bb9087124e130c1ad83110c0602ac0e885f10c0e1db436e915301f61aec09c90ab145902ae2618cb705c61cec182814f015615a43fc823d03422f121add0870986188c2f38fd7062102ae261899b0156053c981853b06c60d6c8788ecd20ba49c411a81b505f64632720c1010b763904302508793ce2afc2bb85f10c0e1db4366805d259e22d23e5c75f0f960de450e507f9ab2302c128507d8c6e095a83cc1af016d396672c8e6f04423aca829c7c301a204da7a0c6471e814086244918292d7067c4b54fe197c612cc94240ad80d6019c05180ad26c53f6680f8be29f6b41f41174f6b82624c5259cc4510b891106220851a963f47f457f48e1a3e62bda467c8e1118611e44674b03803e02224dacb1f160611e459c47d18fa226d27adcfb52129317662e8307859e0c1c7a7c2cf035a3f62181c303071d28567a782f305de28527a7c9ad05d627027a4c63708020ffc7418f4581aa1b5a06ccff501b1098e44887cb0ebe098c50e4e81816a4842535c5430a823a0250cc5d50ba60d324e1c62322451d7e3af82f321ca2862255c4ab1e8a270c7a7839b1e9112ae53584ab1e960e747a349c387420e5c7ad49af93860bac17789ae95ab2b545464a5793ba0bbc52b4f418c463f82798c4cb23e93ab66128f1e9bff067c6ff4ce399c612da536c6290c46005c84f8a6c81b744cc06d4e4f9b763ba41578e76999300ac1b54cbf8c8a393a63fcc7f0a8615147834c7f9ce6150473f4c7980420e325fdd093071d2c2e7768dbf055e39ea536c40107c515562aa8a6c95f3424c741902108952b4e1208af895270a0484d4a3b883a1452424c57d21cd1e9657e847916311dd6198832b22ea09cc5fd473b8c46130c636468d8e76181a330c14d005d02060408311111e01744f791bf13ed135e94d8cbf21810c4604084d70cc227bc34681d300ba23fc1888fdb13b203ec8f3468d8102279a26bc08113ee020450384810aee17bc30289e711fe0b8c04384d68cc3020450644d78cce27ba188c43d2405020602e829b0aee17c404091570622128e43a8101125d0c4602e80810d1a128c2f885770eea245c303876d0ed61b3436a86610be215dc30387770de61dac36a8f870eda432414d915701f62e140fd84c703a61e9416e9125030a020c09c814b18d614ec49e892f069e114462282ef23f632648c88c7f09ae03fc032831104c245fa3bac081124d1a36346808100ba17c42bb86070eda1b343b586d50cc2245a346c08103ab017403e81d4894702044a441d5a4922512040c05d010217c42bb86070ed61b543b686cd05de0752114cd5904ad020604088a70be2017414d85770d1a455a040c5f10aee3ab4303876d0eee1b3437980811e620172040c0811d5a17c42bb86070eda1b347b582290dba04e46648a2d029e2b2c8648727098e074c1718ac9157e11f426a84a281033ab455f8ad915a617c42bb86070eda1b347b587770de61dd43a587270dba0b8c243805d170a07ec7a08a9318f228ec5858849010131e62278c791fc93ab62f8857714d2414c53d81d314be3ab47ed505385c617c42bb84810c0a297c043866714c12a4e2438451152631e663c834f0a3a14ea4dfd095230603ec4df50319ab2302c12b47fda0621ff2809c4b1035e414a756cead00b919862bb901303ab17c48d3866104420752837cea31d5e3b62835c2552412095a832cbc325264a1216bc26b05ad35562c88f1a82a302c46aa402380460542766d0e11d9928fe0128a3e977b030c5de4c85a05632121ecc64707b13b260d68ec8933700ac4cd49938c52264a815c5252055418e835801d234a18ac31486250c4600fc0209288856717d41594bc5a5662f123f8c6430fe106660299290827f066409f474583361d12249c57d092528fe00f8a3ea0c303049284341832a0d025dec4071779006603280189e6b3cd497c505da6ce4d32557cf35155d404e17489069173404c24388b8809f0084042804f242507260e48184a0af12fc2628aca9947076426392ad01d24ca24dfc34f137d02062619125194606e404084f909963b32825cfdb00f94126318824ea08f06d48ba5041892a16563238594a07f191c0ee89888f2304043c85039931e1e444c24de9853637a2679ceb30b5a3bc2615ce2b1c4e33cc7108e2318563682591d20d164540ce243923e82a30b6c015801d155e49d41198151016d322664491fea01b40341274de9820237a2818c48309122b92097c5290ac504a6094812f065540ae1ae8534a053148c890833b24b53fae26386471fd5409e0d084b4a03f029c05a844897e740b45f9501b876204f48905013a42e22ea806d22104a5336666c81369feb02a405981de9fdb3fb493e4fe1897e) (q (ReplayFast.packedGroup 6 0x5a406f8c1f0cda19a4337903b20c21a048b98e6f037a043c73d41e7850e070a0e6c53300a1071e0b081651bee03a428741b7a102356a0d3cddf1f0906265c08b7f0c7105362fd82ef0b2249720a5c5ff0c31041e23d85f8801717646bd800b0a6a0d7c6ac862b00b61f1c053822d04a5002e314800b029614cc1228106829718ac2ec867480171764315800b0a76302c127400b8c5214cc08386c70016020c32f862b0296356409891ef21ee0ca40d3414b827a163c31186290a660fe47ee80830bb217440a6400b8c56020c32f814b00fe1b1c005832d0312069e3128d5923de160c0408599137a31ba0c4c13d0311002e314853307f2197c0d3800b0312082a0d3c2811f89062631186290a660fe47ee85d90ba2163c0a6c56b0ca9052e31485330c4602cc0a5802b07ce1b1c1fc414b8c5214cc95a80830c56233c0a5865f029a1b1c0c4832d21c247bc32a90f68313197c0a68333234a188c0c481a70a66356408d813d072647bc2c1808103cd069e8d281a70c4a0c040db41a78c4613820c4c0a517fe2a7a0a6c14d039a188c098808121c247bc2c18dca829b069c3158b5e829714cc31481078d8e1002041c5e705c6021c04181071fb63d74074814b1f263e5428e8bdf252a1af405880b314da08fc69f414b820e3f6c1718f5d01d201a40a58ed90406080446790650d8e40aa0a5c14b0c4e041c7ed82e31eba03a403480870bce0534467835d180e49941a482cd23ee40da0a6c1071fb60b8c7ae80e900d2020c75181890a5e31ac29d835d005e08d40a641899d4609bc17181071eba052c31380830bce053c7f0929c8297041c7ed82e31eba03a403485d302963a8c6428c0b0a7505365b2900e8297052c0838fdb05c63d740748069010e233c1ae8c0724ca05348fb900e829b041c7ed82e31eba03a403488cf205618340438c070296020c0a3843f0c91052e2e98d7b0bae041c7ed82e31eba03a40348083010e3b648798201119e2d948328c0717c6381480741078106021c26482e3038e14942a78bc31a7214c41ae8107031241bc10088cf0296053415f9207016a28a487941078a4a2f0c1ae84c90a62041c33045258a4a074c04384c905c604940c484c90f36020c043906f19da4054467814d10491496815835d0a4a1b1c29d46618106233c83742bfa04e301c330408381060afc29986c7178502be31291f72021020e15f80af05c607447ed8f5d01d2020c63586758a760d7c81842bf857e02be03680a3015e42e4942926506be112a15fc1d10ce908ae66080fb21821b2c366908f0dd608ac15f4cc18992021c1718fdb031206e466942c1899e04ec1604bd385d6021c5e986eb0d9a1b7486091f925992f4e9218bd303720a0c7ae8ea302723302723c2b7192923d617788f488b3116472351059e26413c78580751a2932e62c68d048ef713443bd8cb8a1fb3ff403950f9883a3dda87acba7061143ae358905b01c60504874c49d09c1439624f874491df059468a487790ee23ba870c02121bf18946ac805b015203548118a6ca1b706d481e50d98c864362869c5ff24c110fe11982350a5e10fc83250cf83f615a230dc5ff0c350ac62fb82b12502400a866c5230afa17fc92d8761016a09fc1c491dc94674b6451950c383f628ea5b6c28916d92f1e8e38bc69bc311ac2388de0a17f0a2448950a781a2302226bc6f30da61b8c26b48cf8406080401748b99172233a850ce8908da36a27b8c05700ca10348334cb184aa095c13791968fd332c43f445f38c620a4c5b2914b04a914c6033806d07f90dee1448f708477113c2f984d108f232e465684750f061e143c387270e621d2c7e3847309f200ec11d837b0a61425e1108c0b1d6d3e3e3238bb18bce3e3a024c0491762141a2a8c55120b11fce5fe870108e2104c3f991729a97278c1778a5a88b3352c22c490d851224327aac0b522293ac610888729d5b4c1c8cd82509d2f4a9488f4cc9803a3322702c2730cb9338e2618ce29be318bc84b4dcb8b3213848e88eac9b332e8c2b54b4f88562d3a55bce73082639ea4b9c4e10b322adc4b98f1e8c3715f430d4d3f97c643ca575c2e7002d19d6815867521291fd66e58df11b96428469f41e789c2166461291d10fea3d546cc8e051d623a5c01d80e100aa079c57548c5899e231284ad2ab005e080c6424fff9ab20fea240c4cf1ffe42520ebd2530902075a851c6230982482a84fc4d11f7713dc7dd912e97bf13245ef509ba5260ff2848c8e902022c1243bc931020221da041c2e103a2020a845c43309b532b66568cb88dbf1c1436f83fe8d2318bc3485089846a4d12349c71b07f50d8604283610d25421e26381d311014176022836aa0871b3436e856ea06704b40998fda91c340cc4705027a41e403a80dd04306553ece1f989931fd537fe7d98dff1b3d3ece0cb819b1b7d04262e891c8810704240414f39805a472a2b7d0c10ade4b320a8c1af02a13cbe8d3805c9d9b081c51d4ea59e5e151c7424e4b90ea39044974df58dea22c2462c4d1118932de0808ae485673e1c36a82b28d83035422344658c4e18a431184e10a3610f423280170876422a0e4c4c703910e661cc86c099630f1480d4ca385c637d262ac6231f65136e2fa84da978b132c725469f831e1a7a59cc4891c812b0e95d8aba947702ac56c4a2da53e13a24e1c58d18ad) (ReplayFast.packedGroup 6 0x32543a4861f0ba614d45338573162206ec46541e78d5e079a001c11b0005039e07388228223096405b4003825a39e46d380f50416000c23783b51ce5000e6d38e7504160e4c07a83b51ce64bac3838fd3024a38340c881110006082c1c992eb0e06195c1668e71066e0d4a166c0f5077e082a07ac12d1cf239dc07a84f500e90afe1d8820a81eb049407a8e71025a39e473b820b0726383406183b1078a046c7398e7d1b4e11bc20380110322096408986af22aa16dc1858199a32e39aa089c70117fa0df400a811081eb04b473c8e7704160e4c15f8e7b024a3834287819501861024277846d059a137424e80f51bee157c74640f581d203d40ac8435035a1c840cc8e6f20760bd408940f582c205dc07a8cfe859b030c37c872308690afe03a82bf1b4e06cc5da42bf9cee04b473c84f50186082c1c982cd05d237dc07481af210a0afc0ac42e9861239dc0968e7909ea21ec67f813901864554166820b07260edc3908bbd086a39cc2058405077639fc73a8e7d174e4c042bb82e9192a28221dbc001059a0c2473b812d1cf213d443d8cff00ce04e406191550416417c81d92ed101239cc1dd8e7d05d22efc00242e9869e39bc174830d1cd6197c9378be90a7a0b4c52243099cee0b34105812d1cf213d406183931806301435986b10d6e417c335872525da10d4739840b1cfe300467f855d10450b360c88e77025a39e40b08b630d6219ac8c78cff02ee43ac6fb42c9884e139c0d791271ce909166f689b0841700046ec41c78a5e2a8a0dec00100b503ae27a84ef1c1a3f7c73d40cb8002106422440778fca37da03ac1251c1900162d58e7e800314940008e7b01a238340ca80d51cee13cc204820b017210d43918681037e01d46ad80d11c1a0014052816102ca091203ac0d51cee000473d80d11c1a13cc204820b017200cc0b490b100e5001624e800500ea37dc03b8cff02ca0f9a03bc077093a01d46fb800502c2032c70681631ab603ac411407580ee00140b082c900ea39ba002c3e7019233fc06a8e77000239ec2048077041602e4279819500ea39bc65e8da701ea39c40de84dd0dce00120dec0011cf602a4238846d087e39ca07ad0b1231d01d60008e7b0c7640b473f40058d6e06fa000c00501a2383403b80c919fe00040b281691bee356c07a80358082042a000c0011ce2035473b80c919fe001403b80d11c1a153c8c7866907ae00d465e82c90cee369c7438df6806b034c00280d10416016401a400582c20004738807701a238342a780d51cee02e406980c91cd633fc8c7866f0d0216bc73f90f521da39ba000c07701a238342a7820b01aa39dc05c80d3019201147358cff00be000473c919f078639cc02b8407000a01d40968d5b006601cc33483b70e2239bc13083091cfd01d60688e0d008a032467f80011cf200141e180d300ee082c05c80a5014e00d465e82c91b4e37dc44c81bc806b39ac7068e6f064e226a002c16102ca05a46fb91ad1ab500060648cff01a639ac03b80d11c1a153c10580d51cee02e405284f5006a05840b281c71bee39d43e6840500ea0aec1668001000a19f4734403580ee0344706854f01aa39dc5b186b70e4a155401a833b177a39ca2aac0d51cee034470680770a9e13d40648bad19fd153e0c981911cde32f46d34035819233fc03b85d70bc2028c6018c05006a00cc72a8d5b01d640120e3c169038d14c62028e74838f071c6ad42bf9cea12742028df5222101de06a8e7700ee39cc0698e6b0b5e16dc73f8e7d07761542087c0e30a1d01de06a8e77080e034470680c919fe043c73c807704162ef4390871f20be1c4c33590811ab60afc003837d0a5f11bc287c11b1b4d0afe0648cff01a238348408d5b0172029403982bf02c2059424e82458f6637da087c0d31cd6035473b82451ce616bc0878e7e857f02e4052908100e6319c15f43b785ce0c34830832710310d762db8e6a848b14c403b80d51cee301460180a906ba0edc2aa8b9c80ef091403b435d8b6e39f2122ce7b01aa39dc27983e680ef39ec1ae8e73019233fc1f3805f00ae035473b8409041602e403b8341116101de12280d51cee10240698e6b04be096c7378e690a5e1c7c33580b9234239540f593390596153c03b43b38b5e39fa1aece7b06ba0ecc73a850f0a61153e0b28df68767035473b84090a5e1c7c389866b076614c60698e6a8767035473b825f04b639bc73480c919fe14c41d98e708a6344448c7849d093e05847648df68a5f082c06a8e77017210d21aec35d0a4b032467f450f81aa39dc2d785b71cfe457c73e443f986a39e21aec35d07cf0344706435d80be035473b8e7b0812082c1ae834100020f9c03a8e7487cf0164382435d8416035473b80b91161082e06a8e7701520e4c1058e7907420e6c73886db1ce50afe6ad81c71ce9082e06a8e770152082c1ae8e7d07460afa1aec20b07261544122c2451cfd0afe61a8e7084df05a45e592c2848b035473b80d3045b16bc735420b81aa39dc05c8e7301a603240688057080e39ac67f8e0d00be06f4335810f1cfe09847fd81910401043e0698e6b00ae035473b840701a238340648cff00be06f433490611cde043c6a98e7a8403048c6d3410f81a238340ca810e837b42040968d5a821f032467f805f01a238340698e6b01aa39dc2038057017204b40918d5b1b4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e473a80bf00e619cc3928405000210d423c91391a8239ca15fce770006356c0998e0d0246369c15f8e73080e0b3473a82e90322458a174c06d1cee02fc27684f31cf6108c2738df700a6000c6ad8033000201cc22b813f04b23ddc73742cd880e02fc019833900e60b2633486f507a50afe00a81331c1a048c6d381911cee000c6ad919f1cf613cc8b140159cee39c48c786690dea00541c983951ce61c149bb8e74802b39dc738918f0cd21bd40018d5b006601bc00a8e79057e39cc1dc80470e0a2a8c73a83fb0266444454388a9099a06041648e7a857f463c33686fb066a0d4a00ad18f0cda1a1c05f845f147a00545a342bd87d205f2122c05f0006356c00080df033e40d494782590d1e265433590811c1908568f58b771345071e0018d5b02ff4b0c9a9868e82cb0f3c1f483eb02ca39c467f866d0cde19ac02f80bb20761a040e38df7205e05fa0e3c0031ab611dc21780e110f61a7c93187e5040105fe0bf81af096244aa0ccd2c31b4d05fe73980570006356c0008e7b156e06540248ffb251e09646d381ab0dad05f620c8001078e111a0b7c0031ab6058c0708e79147a050c73841658006356c1f5908119fd051600086d70832000c6ad869d0d320514735914b04e62f6a0a2c0031ab603840c7869d0282127400086d7028a39fc0b28fdd1ce505960c7806100ae105410a414584ea0a0473580e71cdd050e19e8045077e45b208cc1b9000611dc09b410fa05e39ca073c0c121d9038e4d583651479023606f9172809311ac23882011cf1011e0008d41008e04cc0238e0d07721c141008e711cee39d406184ed0006356c0c8916319fe36cc0b08b450d621c4c9bb40478006356c738803b1cee39e422f83a1008e369c06f808d1c1a144c0c88427138a058c6fb81af0091023604680471b4e39c473b8e790742000c6ad845f0e0a2a3c2368e7b150a140c1fc408d9cee0eec2d88e7c808f04747388e771cf20e840018d5b08be00ec28984270366011c263851b0c620614024c4eb093a12c488d8e74808f144c7068e711cee39e41d080031ab6117c02388ab077639f431085771185011e0d980031ab600040b4816319fe37dc01f808b18324b9c1fc40359fd237da001c035009239cc6018c05008e39dc00183bb1cfa15740024003809239cc001812d024a144c2138bb2808f00d401580491f3239ca01ac047006901d61ae8e7c8093011c03a8cff0092039c6d34049811a011c00184c5025a39e40248e71072e11bc551843d1cee0fe41228df7024a03a4842851880eb02340968e79009239c41cb800300ea39dc21e81c6811b143c0718e75081a0232071c001008e1d8c67f80751cee0dc40968e79000613b408d8da708de023455b85091c1a032c90f8df68197254443d408d808e04b473c80491ce20e5c00184ed08de2edc3838fd30d6a1f942478df7147603a46f94075825a39e40248e71072e000c2768407017e10d4390811b20be4bb46d34049825a39e40238003000201241fb84c5097e33fc15f8e7300ea023473a8f9b07da347473b8e7b0a262adc73f80bf08d61dc408c8df71bfe369c0a280e30b2614e203ac2bf1ce604b473c839b00e90236023800100920fdc67f8003097e04b473c84ed081a0ce408d8da7024a11bc706837d032202ec16687071bde05947e986811bee21948aa87b305da06b47374049809201d680a8e7680930afc739812d1cf20e6c203842f000613b408d81251b4e1654706846f00220644061825902261abc8aa82870331011e065800300ea33fc024816f1ce2011c73b817d1c1a05dc6fb818f09da058406181bf0d661adc392905f07420234739852f1361023621a8405243239d2024c16f1ce2011c73b807519fe05f470681771bee063c00184ed02c2030c0df86b70e4a1ac482d812d1cf2144c3f183a1177a10d4739840b1cfe2e9c4e88e6f1cd20af40a1849d1fb9011e03a8cff02ee37dc0bf8161000600040968e79008e106c1da811b1b4e111c07184ed180630141f58e750a0e39ec24f846d081e1d12023c12d1cf205bc738807519fe05dc6fb817f0006131c6018c051ce60e5c02383eb087a39d42838e7b097211ac54e404782de39c419a812d1cf2015c03a8cff02fa38340bb8df7031e01840bf804702c2000c0008c03180a0234024824920da141c72a8e691cf600f40f289ab0e06043c327404989da00046018c051cd603040df86b320be26ac73d8049083a111c1e4933482df405473b80971ce6101c03a8cff02fa383400184ed02c2030c0968e7907360ba204bc0011a8101de1f78531086901d603a816f1cee000c04b8e7100ee04b473c816109da06e4289820b1ce60e6c20382e98a1e0b360c88b4508de044c357420b87622e4a0b7c09701eb39c400083bf0f8501de05d8076812f025c05d8074819704b473c40978a1e000c01b816109da01cc3378681168a01de0e98e0c8007082c1c980f5059a39c400182e902c2032c1f58cff006e04b41da811b1cf239cc6d3846f00ee01cc336866920761fcc3f28e7b09ce37da03bc20b01ea0ba4065800307d633fc1668e71076a39cc0968e790236369c237809701764474706870702de3f4c03b40cb81ea032c00142e980020494706820b01ea0ed4739812d1cf2046c6d3846f079239f40018419059a11242bb82e90ae62c6c8f789b485d3) (ReplayFast.packedGroup 6 0x109c1c48021037900367d484e0800b001467f809d1c1a000c6ad8169002a00340b2817c800b001473981a50019001604e8e0d017e0fac73b80031ab6001473881111bee01840c78119028203bc087806d0002096405b81b51cde099412f8e6b04862c0c11c41418006356c04e8e0d022237dc0c7806101de043c05f83eb1cee0fc40028e7100da00045e1818505ba046412c80b7036a39bc1368265170639fa08cc395080e0cd402b80c300761c445524111821e03bc0d784b109d503be05f83eb1cee00147388395080e027470680c31cf613cc21a872120be03ba087c0bf07d639dc0028e71072a101c04e8e0d0186000c6ad842307b639ec087819509e606fc21a816102c61c746fb87f323d6369a05fc09d1c1a02fc73b80c30232108c0884119823202740068003182e4abc0a084ff0d7612c42ab4141a55e305c08c809d0006139c35d84c307c5046604e8e0d017e39dc06181119cf60654279810f037e058460b410f801a043c0d28e72821f001473886b320be39ec077c049136102fe0be800c813b04cc0064091872a101c047d17308e2011e34b870b176d001600680031ab6001467f8047002a05a403ac1331c19011e15e800c800b011c0068f9107820ef473b8e7d084a0012023c3ef24cd003604e8cff007e023c0068e7107de0ec47c6400d808e05840478343084200346fb80751cf6066c0018d5b01c2027467f8e79147a1a0c5fe83d725e205046d3849d07be0fac73b89c50121011e047809d19fe00fc03a8e7b001a37dc73c80031ab6000404583eb07de39dc73883a109de117c05f848d092211b430180471b4e22e408e81631c1902fe0018d5b01c21cdc39a868517fa28f49788163017d023e04e8cff007e01d473d8e790006356c0008e7308d6023c04583eb07de39dc73889b126aa4b8a047c0751cf639e4739846b156e000c6ad800d1bee038404e8cff02c2038c73883ef028639dc0e584ef15461d141e2849d1cfa347463f856525062c4203ac08f013a33fc1f78e7107d639dc73c80031ab601d473992e30dee1bec380872125da2ef405fcda7012304747064075811e027467f80bf010a021c0018d5b1cf20fbc738845f00760fac73b83a1001a37dc070834300ea024473b80031ab6058c70681a901de0eec5d79117076639aa077c0031ab6058c7068e791ce2117c0008e7d0a7a30342bb8afe80eb023c04e8cff017e021c1f58e770002197c3bc8074817f000c6ad8e79013a33fc04783ef1ce2117c01d83eb1cee0e840068df701c2000401f808902c2024651e868b0dfe0d62047c08f00421d6a047cb531ce2108c0018d5b001a37dc070809d19fe39e4000808b02c228f434183d7011e38341f1849d0282065c176408f8006356c73c800d1bee038451e8687031e271473b80bf03660462006c00d1cf6023c0b082cc811f043c73b8e79013a33fc0068e7b084612c48898e710006356c0478da701be28f4341870125da3394739408f801a39ec0778fd0806b1bec3908bbc801b043c73b809d19fe39e41e780031ab613bc047809102e238340ca8145018606fc35986af20764bc46d381ab001a39c41f781cb006a0f82006c0c309de06540df86b30d0e1abc03683cf0006356c00083a1147a0024006803502220d02048c08f013a33fc0878e77007e39e427784cb0006356c60b83ef07e239c422f88bb0a26327c2888643023a22744618da7051215dc1748e6b1cfa2ebc739408f813a33fc0878e771cf213bc20480031ab6058460b83ef1ce200ec22f83a1011e10d439086fb06b1023e0878e771cf2027467f8161079e305c1f78e710742000c6ad803b20e613bc20481390122023c06180c51c1a39ac08e82430cbe369c7348e5508da07944b5845502d5043e04e8cff000210641f5810f02c24b92087c001013a33fc1f5841925ca027467f810f1cf60fac20c8e7902e238341f0814589e2000c6ad8333067a0d0c7388e7308be0e5c2358738821f12c4350409d9cf2000c6ad800100de00cc04e8e0d017605a408780151cf605146fb84b1035e3e6c36b8e7108be05bc6d3926909da139a0b7c4b125ce08544d182dd1836407a0a2c09d1c1a043c73d80031ab605a400a8e79023206cc05f868702dd02fe3598144813b02741a18f99013a108473c80031ab639dc00a81671bee04746d380bf19ca39ea05fc0bf081211b4122409d9cf239cc04e8e71028639dc1cd82be813b39cc73c809d023a369c0018d5b072e0ba415f82f58e3239ea04ece7907260afc0a18e71013a0bb608e8da6813b39cc19a80031ab611bc176911d013a4a3c347865706a90bb622f80330e06195c1a842e9a5e23f544d542bf9ce639e40018d5b1cee005405f816102ce37dc08e8da705d2156c73d84ef057d0ba627682bf1cf60b36258908500561afa15fc4070fe622c2087c0031ab639e405d819502d213c400a81bf02861acc738905f1356043a01ac7011cea10842128e731cfe11ac2c88664802b000c6ad801501be369c0708034802b00540008d411cee39cc2038015057e39e416681cb017e000c6ad8033000201cc336867320be1a1c3928105086a2ef427784791c1a39ec1c1869515460f1473e85b718fe09d473541cb8736072c73942cd857e005473b80bf0006356c019800100e619b43438105059a0e4c3e142cd802a000c6ad80331cee)) (q (ReplayFast.packedGroup 6 0xae472b8eb51d763adc01e80f8807342fc01c829305723b0201cc577129500669628b34802b2f146b382368013366c6f28f7f1ca634a47be819f000b13c48b14003814e09d45e840018002025c0048e79002a39dc00080051cea000c6ad8e7100760cdc1d0845f06a2446c37e849d0d6a00641dd8e7d0aee124427680ea8033000c6ad8e71000a005473b80091cf2117c1d08fff150900260048074802b00247068133202a002470682ed1cf239c400083b5000a39d419b80031ab6117c01d83570006356c0048e0d0dee2ff497882f480030024706811d1ce600247068da7002a39cc0028e750672103400080190d1d00d616582788003001473a8e731b4e00d49758393067210340018d5b01be015c03280010fca4d3c6fb8e6f16ae395401c83d30e2a194c0f28c3d1cd100d60028e750672103438180198e260f4a00ac46f026639e2004c009002a0272004c009002a39dc27980c3000a39d420780031ab60e4c00c8e73006a39c401d8337086a1c841dc86fb25c239e201ac019076239ca00cc393000a39d419c8009002a39dc27980c3081e10d4390804b20be3aa200ac015078e005400481950006356c03b801919fe42048b1866d099a40ec96182008033005400c8009032a001473a80031ab6012473980bf006a3dc2024c06d0092005203bc06d002a001473a90151ce20cdc0018d5b0012103c0448cff009239cc03b871307a101260028001180630140244089866e42047fe83d080932df41a280210056106c82883f50a1618c40bc804880ef00640028e750012103c0ca806500ae02fc7fd406d800a39d480a8e71066e00240018d5b1bee127c4d486a30b922412024c15718c2022201ad03b024601240cc40159cf2405473880051cea000c6ad8009006a37dc7f48014806b03840b1849f147a45944d440198012000400c803500964ccc739404b8092002201ac3b5078e39cc2358e788033001473a90151ce20cdc00480031ab600641c983b5078e39cc1b68e78803300d46d3804b1cd6096480a8e710006356c00c80e11bee01a40d58ba31ce62a8c1cb808e803300d46d3804b1cd61b9472a809b012a40547388009032a001473a80031ab600040368e6904ca099c0f28e6f1cfe00643618bd50d0201a403384ed19c206fa036c0351b4e012c7358259202a39c400480031ab601ac0368e7f04da39bc0d88ba31ce601dc071808f824639e203bc0031ab605840b4926f19fd01b60028e750012103c0018d5b01322f540d584ed1bee058c872404b8002097c12d82611cde39a473f806b0d8500d680a8e710012071c67f8d590006356c06f80051cea103c1c983b5011e39ca004ce7b00da001473a8009081a39cc2028e77076a00540d9933116f9005600181b9026d00260368e7b0012005406e8e76802b03d400a8e7f00da39e40048393072e0e9473985511cf9002600a8e7f006a39bc0368e7b0372000c00080cf0012012c13280771d2100260368e791cf6000c6ad80530012015c6d38e73041639c422f8104819f39ec03681b90006030c05d80c11cee33fc7358067013201de0d98136809739ec00a8e7f085600d4737819300da39e40028e7500ca000c6ad800120ce3fec38886fb0cd61abc0258cff00ce00fc03b81631bee06bc05b82751cd60c340e184ed09ea016c73b871b077e39cc9718e7080ef064c0028e7500ca1c4435790670df6292c0738b6309da39ac73b8bd5077e043c738404b800606da00ac0ef1ce2012c67f90150029012e0778e7100da39ec0008c03180a01dc1c980dd1cee107402580cf07e6046203bc0ef1ce200d4737826d00da39e473d8001180630141058e7300ae01dc73b841d0096033c1f983bf02330b8c283844480ef064c0028e7500ca000406184f52676292c392816100ee30c2077c06d1cf2000c6ad845f01de014c0048da7173633fc08c8105800a39d419b80031ab600ec1a886f70dfa1bd434483d1020a12740b0816323d637da077c0051cea019401a8e6f032609b40018d5b01de046467f80bb26a63fea08cc3931ab103be0368e79006a39bc0018d5b08be0d3c07780c30176030473b8cff1cd6464c73e810f0dee1c043ea8e73076a1b9429e8a94821f001473a833700060d546ad40ef800a39d4032819304da0cdc0018d5b08be00ec83386fb06a100d60018d5b00da39e40778e7108be39ec00080351cfe2e9c5df8cff00d22e6c0708df6806b000c6ad80ef1ce200ec73d81b5000200d420e903d1cd206e4133810f178201a40338df70302288467f878b08ad043e0028e751cd239c4735810f0d8e395480e81118d921724550410f9cd616b473e40efa02a00d600a8cff00da39e473b8e7b0006356c0778e73021e39c401a92e2821f39dc0008e7b002a33fc0338bbf1cfe16ac73e83c5013903be0008067177e39fc0da8427016e09cc11640dd9cf20e4c1d0839b1ce22e4c739406d9cf601b406e809d802a027206ece7b00da000406e40158006356c0b48014817f02ec04ecd5919fd01b61e183c700da0f2c7388e771ce639f404e8df7035e009c00085b70b5639ac7ba8e7e813b009c0028e751cee030c0018d5b00760ce4206805700ca00040708163002a33fc2db85ab013a39ac73f8e5504ea2efc99f8e6f0dee1c5c3258e6903c2090c11c409d800216dc2d58e6b1cfe09d43bf406d8772) (ReplayFast.packedGroup 6 0x19147db8cbf00da04640b585830c3a174c2eb89d71546099c17382f301ae289a133cfb9152d077665f81dd1639035e16c8e4d06520cac06b82910a75077621986451f6e01d40b5858303ba11fc3bd82e70b1e3c3c1098fce83bb11fc845416b997e282c02e807500da32fc8dd8b16823304643228fb7197e05ac2c1894682d7046403a8cbf128632fc08c891d02320d3c65f893508660cfc496411985be19140868fb680eb19140ee819b197e131456e406d80ba01b403a8cbf15b901b603a80fb0c8a32fc036816b023213140ee819a82d713b40b54119823223720b5c0fb00da01d465f816b0202239a0b5ccbf00ea099c07d806d09a222fc0b58a31197e01d413386451f6e2bec2c18a97038e11fc26082fc84cf01d465f8ae701f632fc03a8991020201b4465410d9816429c1984075821a191403a8cbf02c2025c0a082df09460172086c10d0c8a32fc133827902820b7c4344279812e01d2133c0750c8a32fc1708165812e050633f919b065104360868075197e07740d281410d21043602e8101021a03ec0b28aa304ce121403688c684cf01d43228fb70422000457a8d5482cb040408680fb0c8a3edc2c1806d1191043602e807501f619147db861d0bd232fc08080ff020601b414d856d0c8a04341088323000221bc173919b25fd04362c8844f08f213440e7820b195a11d43c180530b8a16e43d185830f2901d602e829502ca099c080888500ea0ac4444407582ca017413381010c8a22142278cbf00ea03ec7db81dd21ae0434132858313b2069423d84bf08ea1354443426782ca0a543228fb70c3a174c2eb8cbf13d2220c13c8fe904ce07744f489eb0b0627646ac81a506f233a431b86911be240648ca8bfa852b017407d8cbf13da0404036888c82cb03ec036c2e10c8a18742eb816503a20cc409b806d04e6034c7f481b1003a38bc14a8f6920da4632158c591041608ea13cc05d0c8a03ec7db8cbf020227a44f690d704cf2bdc4f585830416274a132c9590202222a036c64500da0caa122cbbf065903e6122847d01f22bf2122cb1901f30d6c47084770aee091423e85ef09062a6421e903f23de29848eb90bd185e1ddc26586f301f2144a122cae911c21224551903f0101090e144891682fb14ec2c34163842227820a5c29b1ef60bbc8968221056104ee0a5816316521e9409d8c290b4e41120a5c1630296075c5a08afd1f8229fc851894882d705ac0b18b3c82d7082c0e787830e4e1b742c887870e96099457e8163829613440b1839302d6160c0be8591039e1e0c3c386dd0e4e1d2c132831b13de48bc530417d8b0647bc5808fc106362a020b5c14b02c647bc1c981d7168616440e787830f0e1b74393874b04ca075c582416383ae13440b18433041611fc27b874d0d9a05ac02e92bb216607ec9848b0082d71b3402e92bb1609058e0a5816305e627620b1c1d709a217d485a87830f0e1b3436e82c10e9605ac95c84db1f4210cc0b1896312ea25bc85188ea82c74b340b190c082d742d43c486f30f060b040eb847908fe331c5278a911536428c48c414b82d605f40a5416b84f205ac13382431c8e2b5a121c2bb09a217d41218a150c81090e3c486f3198e296a0b5cab309a210cc23f84f70e9a1b34561897a829709e40b0814b14be05ac121414b84f2099c1228abd02963f0452e424584f20afc15e90b50f121bcc1228cc714a90af617989da84f3075c13c82bd04ce2d0c56082bf89a217d423c82bf0e9a1e0c27b85a70c790afe39384391fc90af60eb84d109da2a3456a847f09ee1d34366898125762b0213ccadb03af13447b681d684cf0e4c2c881cf0f061e143c386dd0e4e1dbc3a58b3504ca2b041c98591039e1e0c36e87270f0e1d2c13287890de613441228a5505d606ec27d85b5062509962688479089e08ec2318f5709f109160a58aba8487090c1228a89039e1e0c366896d25762a12122c24309a210cc105847f09ee1d34366897d25762af2121c8b31152082e23f820a84730b8c91d4237a0563ce2116c5ff228d085623c8cac841710cc84f420199fa431a0a1c6430285039e0c980e6815f188c05741a795ea069a0f2c7e90afd072e8808eac838f18947d141c385c634aa0dec3c5206106de39d836283570f1483f41a58c86066e7e68497261a14541e48b871f7e00747e84199856e125c26c4165856e05920c7c62321c20f92005c627001505f60dd8a3282f328141778a7882e32ce457b416f8422166474c416b8c8a0adc30d40898e4e432404441658c8a42a20abd02b2129052e2c1831a828b35d430b8d90828719143e841418cfe025a08cc10115ed043e2be814a820b131463040f983723d9207ac87d055903be238826e81d74a5c29b40e39c0223bc71640dd98fe3872067c871128206ec489408585b6095c8248085046a00ba05fc2d92045027616c823305f60b4a04dc6230bce020c03e8feb0101025e1088000812b02544a4895913d627d48df847d192e222c8ac80fb05c6021c3338fdb03a6280a04ac0810be2252416f8097012a132404381d10316182407d876d22a21c9c81c4095812a025e3fe903f191102566ea805c811f040446d408988a226fa03bc5ed0d1a152a03ac591111901b69bd8136809713149004049827642aa01ec3af203100e601c858d0726161429f90bf040e0a4c1e283c90776))) (q (q (ReplayFast.packedGroup 6 0x370408e8e2c800b00c478e805b008200743e18d5900f201cc77d8d791e32117c68a8005023a3704978868f0e261a148b38e0103460564382849d1e160cdc20783d0800b35e478c8d151c5a0654002407980b601046bc87c3004235640998da502b60e22039c05b004201e41c4403180b600840188b8b1e0900c65ab8d590f86016c00e8021008201cc0188efb18ae05b478980e11e3204cc5c78385030213247c981af201e12c41ff40e1872e14f455940739af23bec68a81611b4a059c099811d0352380478c8dc102b2421424e8f0b17163c141cb846f1b8900c602d8021032e00c41c48f048063016c0208d790f863bec018801d1ab2345419a81a11c5a02ec0398e01035e0564842849d1e16103487e83d080e700d46ac8d1500b6007c3e18efb008235e40d08e2d01760cd45ab8e630062038411f8f19024637040398669027e41c477783d5000108fe22f8b9a834304cc9978f18832f109c20e8f0502da3c4a03cc05b008235e43e18efb1ab234540b080791c0206040708133023a074c78c8dc108be28f40cb895d0d0612745fe8e8d1e3a45ac192407982c202d402d80411af21f0c77d80310036356468a815b1e0a05b478980631e3a02343368078811b417c81d89ab1e32048c0468dc082db1f0c77d833500b600c46ac8d15231e0e5433686fb06a5056e2018efb1a2a108420d8f0b1e260cdc164918e82a30b347ce41079ab204b468a904f175635e2066c4c10c7102be59882111405026e8de80aa80cb3c742a28f0280c7107483c406183b2131c323932902a2068202fc087255900d601a805f047e42f202fc85b00c601743b686a700c2017c032816d0f510196041883480c7018401a876d21921b74353806500be1f243d8806301561ebc3de82c518be31143da878d01361f02031c76d0d9a07ec8d387ae806b0b0c17a803500c61f1462d86ab0de23b7a031c8630c8600d424b87b1051200d4431814d10be043c3e4403582b600d417a80af15ee2134030806500be31143a186ad18be017201ac0af006a018403288510952211a01ac85b0e861b8c4318643006a041c066806100c62084653881305b62ec441a42f5806a1ea20adc0af006a033417a87930f3a056c3c742f5815e018403282f518b61a947fb84a50fbe20ec08091e10fd90bd605780cd00c2019402f87d3103a12943a186ad18be206a057c0cd015e00d4030805f00c61ea44098821194e1b84355816d00b902be05788348587033441040af819a208443184c1006a041c16d9201015e08fc3d488570376316c35286ad0d563e1c3aa86f10c7a0c5427d423f8bee1fda057c4c110c600d408382db2402215c2688846806b218c0668035015d056e177806100ca129486892b6815f02bc03e80af058602bc3e284d10f7d02be41a808310b500d617a8e5100ca017c03186250c46056c01a8b51015e2d6201ac15b0d7a188c3128087215a0bec01a823f002e02d41f142fb82b631040328063171a30843b48d3b184d0bd6321806500be018c17a815b215e2d4461090ad1f9634ec87d42f5819a49fc16e8fab09960b0e03080630f6e1efc3da87b10bfa0b0a066c0cd10c604a624b806c815f481c0574107a34a056a066c06100ca017c17a82fb019a214c41f8c450e821d0c39486ad0fce317c3d587cf020e03ec7e3884a820f0bd417d80cd03a23f6c41b40cd820e1f7c036883b0932209c42182b70c8a179402f806309c21344230882f0dc21e1c16290b5100e0b9c16c8f93065204a43ce8101019a3592083c06d09320adc32285e500c2017c17e87430d5a1b8c08382c506260c2441c8c5f105a3e4c3cc4309856e1914036849905fa1d0c37182c506260b64864874d08ee01844cd8ff0820f0bf43a087310fba1f5c3ed84cd020e0c243f0431385fa1d043988803100a1ffc266810710160c2630d885e85fb01840328c451f0220e217dc2f510b221343f788450bee01b423b806100ca114c26a84a90e821ca4398849908e620a457b83791fce217c1a7866310a90bd643182f505f6071c260883285f70bd432285e505f6071c30284c10f2d0bee0e384c10fb220ac030805f0202317c35487291f8e20b217ac2f50f6a428c40042f58c8a179441e860500ba018402f82c50dc21aac62f879721461e32176c4a7049d0b3682a825685830ab402e42bf805e49c49a342bda11201f214acb4115be020c4a7429196e22dcc31c406d856e01b213cc1e91d29099e10e80b525e507ce983919b049d0776053907482d7015498f4119843e07cc33f865c821b0bcc0e040d784ae010c4b040bfa0c6437a036c05d00da19147db8c0b214e043460480bf064d01d67ac8f730a8e3a3a036c0d70c8a3edc03a858313b204643228fb700ea160c06b806d0c3a27a44ec89dd11f21cf485189f313e210cc0b540758c8a3edc30e85d30bae17542f28faf0c8a035c03a89f50726187447e859113c61cf44f5823b14050466322861d00da035c03a820b03ba0de47db856d0ba614ec0fd8267023227ba133c72b0e5e1d1c3698ff30a91077650189e30e7a23f20b5c4850901035e03a86451f6e32fc06b8583042200040a082df1291046623d900881af191430e85d31f6e32fc03a82110b0e0004880853a80eb19147db861d0ba632fc03a811902d6160c06b81dd01a2034c76a894283bb2d5c29d40d783ba) (ReplayFast.packedGroup 6 0xc1dd8099031a00e418b813f000604841e483cb02560394061cb9f17ba326c6078c6519062dec15780c304d2101c161409980720c5c0a4813f0006172c2e385cf0b9a026409083bb079649ac095856b084a10ac62a880d056a32745f08c1118d232945d08269002107166448b1e829300e400185e70b96171c13882750292044a01cc1c504e217942f38635007208c4009428d8bce025451d41c5a32e09d42e385cb0006179c2f2858502930eec2b5413f827e28a413985cf0c6a179415c8c431d5e0b3c04089bc827f0c840018031823a0eec1e5812517223124628846f006103962f385e5102e322458d400381a6000a00cc567167d000e0018019076604fc0e2828d01ca0df42cf923681cb00640e2828d076618cc2f285cd01ca087491b841f084a10ac82084b523a232ba072c0190766172c2e3856701c904fe001801907660e4c31985e70b96171c2f285cd167e14fc2b39237027e107c212842b208212d48e88c93190e327498e87030cae052409e8bf88293179c2f2933f18ee0f0c58f8ca4827f0ecc2f285e7167e48dc0018019038a0a342cf4003800600661d980190102179c81f8ad88033179c5998019069e17ac2f38c890b96171c2e785cd077a0f04217844d09960ad462a84190732263c91188c91266052409f808087830f3409a857718ad0e662f585e7191210bc268844c803317ac2f38c890c121db43938399077a179c64485eb0c121db439383990dba173c31a85cd0032460c234898f13ea2c2407d81011192196c4bf8ce3259228e21dec5e715ca28942c7923723ad0e662f38af71fca2c3a0d6c6330c6a18b42e6832b036a06b41cc8c5287670ecc07c8577077232a21dbc5e70bca23921d9c5e70bca2d021ccc4b705690df62f385e506f9000e7aa8b650bce172c2e385e5016e000c1becb3f01c90ad62f38b228133172c2e380991b3107162f385e5129503962f28599184a32ca066c37d01ca04a40e280cd13ae03345288a97056a0e64456810106522a8a1ccc2b501ca0df47d584cb02950ca6177829b089e0aa436586d105661cb423142b5819a25c40e2c37d01ca190c24b810f156503961be80e5038a0adc4248ab2838b0714529423b8dd63b7a0e2c9d901ca0bbc1be90c50dd61b34559930903f63cba072c0cd13ae039411d80cd12e22a8c5558a97056a071445642b586fa0adc2f2860512e508ee0668971019a2a8c4eb8aab06522942072c0cd15562a8c268837d13ae1914528814b12e10336545837d15660ad402e823b115e01b423b80e505be19142f2800b05d203345568aa91532133c0808f5b225d08ee11d82b593b207041778a528477276411d80e482cb14fc0b2423b86fa1914171853f056e059201bc625006e01f2072c0e511ea44a2072c8eb121224641be85910f7601b423b84971546246c22784d1039e32b423a87830f0a1c9c11d8fc701ca1d4c08182b4870748b426b878886fb2ae41be891f15662a2c174808086fb247c5598ab9155a2a2c04188af06b62a621b6c2e317a50d962fd90c520023fe21b1c87f0202254a1aed24711bd0d6e912805c82e301740b888da86b3225c43e416b891205aa1abc13500090d5619c805c86a73e0c4f3435194222c84848922a86972514243892e868b092451d413f827e4b021a0c97b1f06283219fc05d1f0623fa19cd1a7216626b219bc46b1bc50c4e22c8b1d06263722199c8c51b690ca6268814a83cf067c0f343258b363cd2191c5bb24b90c6e16d8f531fea265474b43159f6a4232189ca6b1d490c2e2be85ff0fe10c2679f84f11c71068e0c9825f01ce1a040d142fd8dca1f1c29e42fb9c822ba217ac6cd218203ec26486dd05c23e3c95681d907de2bac2b742e9898a002c8bb42c9971229b211ec5e7047905ae2458af6806b00d40b542c5806a2d6a161c03510c10ad601a85b8853300d41cc4287806a0ad213ec0350cb108fe01a917e83e700d414c41e7806a40d20e1c0350c95068e01a867a834300d47fd4197806a1c42018c03118a105b6215858a82cf3bdc2998e5e82b744040f9415984fa09c4193413f9a92070a089c58500e6161a083ce810b1503be2c1835f0a6a174c30f40e3a59e04048f140e195da234c0808ccc81272c9446b922515e1023647d886d19de040449540798512243a039c49900d900de16e927e80632b8c5b8400786860d2c2b540059ab2001405280a90172035406980d11e263b040188073025a046c01a8e2d1b8206440298f1909ea345401b816101c61ecc382849d1e16101400386b11ff60a1c8aa40078e2619ac1e88007199500de0c88bad006e1b6c77d4073800a00c40688e2d01a63b0406a8d591a2a35e46d290810cde1a040738eef00e6370409b8191020e0c2c8e340739a2a35e4840866f0d023c4c0918f1909ea2d8c0ca8f1d17261c1477d83a1220900c6782800501aa3c4c20380d11c5a034c76080b91ab200c478c84f5073601cc08d8dc108de00440c8811303cd01ce71684f51d8234546bc8da5210219bc3408289012500c601a800501aa3c4c203805701a238b40698ec10172356468a8123025a37046bc819100623c74083908106160c343348eef0e222ee41308f208063064427980ee800b356468a805b0f86010477d8d7900623c740028f05011a19b40398f19026642047164073866a117c1cb82e91446)) (q (ReplayFast.packedGroup 6 0x20456d404180820064001862d008e18cc09a8131025605c46558c39173e32945ee851501be098420b871b047e11c440640418032010402385e70bca018c1e383b5018632a2031c1490083011c06a83c90d8e000c31985e70c6a356402d8257008201ac09a813102e22d740318bdc80d7000c31a82570c66179c3168c5105222d540998bcd00c7062c5f240478bce1794035804700c6024400c85e70bca0ee464580c3a46e2cfa035c01906e201ac91b80c319562e7c6528ca908e2150458e40c380d602441e181350032000c62c8b9118a6313462b8c47185a09840cf80c505310246319862d0bca126c099851680d7179c2f2804700c70f2c2c640478032000c6558c39003716bc64d4019803205b409081350256061400d83c907760f14406804702e22e7c64d8c75194a037c0484047803204d40958121030a05b400d83bb101a0f24098862d0c66145402385e517b2205458a401b8036061400c8635025604d409086330c5a06246548ba5101e32ba00dc01900c6179c0b68185026204d431686330a2a04f402385e50ada01ac1da81c5003501ae2b6801900c6179c103812b000604c409e816d008e172c2e385e5167e2bfc4d2856708520ec4061806b1fb60edc0808b69044a2dba061c1850006179c03182070c6a010c60e82cd0c660fe40618c16830b00640958131037e05b2061c0630086006460e81eb026218d42f38207025618cc0c28003059a03248cc8d490b9e173425a90dd016e0a0435c406b80c604f42e385cb2432159a031c019026a06dc0358ae3008e1eb407d816d0032000c31985e70c6a18b42f2813100b2252c40b8257049e146c21e851504f6018c60b406b80d6011c0db87ad01f605b400c80030bce18d42f28ca907920eec1e28c9b190631d44a58257049e0324098812104f62f745cf819101be02446528bbf0186154c7e4406b808e000c2f386350bca15b41148231003601ac4a54231845206dc0b68047003209141df812115c608c4638846f17290916114856d02da00641e686330c5a3dac0724229836e05b402383b5076208a41188003186616dc63942318bce179422f8afe8453000c1148c38836f00640db8170845316dc64d401b981e32a42e585c70bca320c2b3801a82e304d40b841b782da00640db83c90262026407241b78032000c31986350c5a04ac5b38b6f044e06220b6c0030c6a4d6c1148d59003204ac09a816d008e18cc31a818b019a1794498887716f611ec49b416d82620062023c0190262011c0b680fb036e06fe02c8019024204d400186350c5a17946688fc3048906de066857b02da03340d680190006179c2f28135187232a42c4935b0aa62fdc1108c0e835b120c571416d803218cc2f386350c5a17940b680cd025615d42c6818882db0064095816d008e000c31a862d0bca048402c81ad004e2efc1968cd0835b011c265858f185d05b609a8018808f00640b68047026a06da0b8c12b16f5011e0b886330c6a03ec0c58d59003204d41c981710c6618d407d818502c205b40018047035a08c461c8bdd194a326c0628195081246a40df831f0d6d011e1c980fb0bce0ed41df8fe919122e7c4068bdd194a31d423892c30826011a0b8c16d02e209941e380190256163c00185e70c6a18b42f28121191233447a6860084cb006409a801902e205b42c78003035a06dc1188c3917ba329464d80c5081246a457b805d02021e840d186008463117c5ec8af6836f04ac2f385e5038a2dea0d6c0e5000630e464d8c75078a16dc654417182da006431985e7019a05ac5f98135194a326c0b891a918ea2bdc02e804519920dac40f802d16f606dc080833282e305ac2f38c9b23520e8c0b8416d803218cc31681350a2900660018c2d003206b40188c5703920f1c0b641c981ca3142018c3c5188e0f2c62883bb18920f246268003185a18cc31a862d00622f346b784f515ee117c148811b17220044237828514c906b600c81ad18ae2fcc0e485511891072662680cd03920e5462341c98c66179c022836706d60cf464041ad8032179406681c918920e7c0d641c980321794066818d188e0e940d6c49b18a106362f388308033179c00c8c4d031a03340d683a3073a311c4188c48835b06342f385e51385063600c86330c5a063462b83cb0062146a0c6c003185a00640b6c5b7189900662f385cb0b8e17940af83c9076a315c00c815f0792315c0018c2d027a089c5f7415f8bce179465c41498bca179c682413f87420332089c26513d50266319862d1101018e20e806303921122035d307049d00e62f385cb0b8e17942b08b3e803715145a140038072000c39f80030b96171c00d806b24b600847d6401b8132000c2f385e520b216246458d590dca305400d4099800603342f385e5013216242b880d30f8e016c63d8021071a322c1cb8ca9026a315a04cc06b0006172c2e38563246e034c02d80211a1d01ae001935e8073000c2f385e51569006e06686330bce32841ca8c7b06ce332451f80452135000e001801b00d600940338d372131000e2f285e71682000c0af828c8007026401c80030bce044a04cc039027e000c31985cb0b8e02641dd83c90ad6410431a862d065605b42e585c70b9e17340d68c5304ee315415a40998006052401c813f0c66179c2e585c70c5a179404c849520821454852899e8133) (q (ReplayFast.packedGroup 6 0x1c04082e9015607ec55f82c100ba040445a40498092013c0404049924e01240038083098e15dc326876d0c060204063890700ba33c417a90ce809305840038083009200c43a891ef087a0f3c04484cb25f902262bb864d0eda43240b584a123ad0126311808101c621d2003c0070aee19343b688e315fa017439387911631001e0408049000e0764027864713123b32003c9490aee19343b68b33000e00c457e808915b1001e0408b33031a292404e82e725aa001c2f08b3d1e62324204ecc4b1631001e0a7809d25aa3b4c15e90e30bc2175c2ef89d1042e32445a78007065e3da43ad418d8aee19343b58f87141a32ec58c404d85ba013451b418986960cfa0c2cd4901590226243808880f712d401840618af20332027c19900f60184027804915b5018603d86472172131c041851d018e3564030407b83b2131c24a828b030a066403d8577168101ee24a828b098e076403d818588ca45da03dc4950516132c2639041207e10ec0cc8b4114763ce403d8185251901ee263807a830b0b9c826417188f603320b6d125006105ae2bb8c2e82bf131403d41499df23bd424f8dfc821b3ac44334105a2fa2c72001c0031fd903f600182ec81cb000c1a440e380063faa070c0031f25031e0018a2a8187000c0f1409980063e5204ac0032009024e001927c8123000c71b408d8006318203dc0031fad01e600181f480ef000c1264071800607ba037c0030c7101ae00185e2802f0124055806b0992020c2bb80cd002e01f40b5860b0eda0204170805d120e074482182f311fd005e001808105c202ac264857714563fac0ec8f410ba21764018853b069e264c7d9806f0a5646741ec80170cf2467c549904723ae33142b5406f89120c64810406b8092180c0668569069e0204055857700ba01ac460892f05d205ac57b81d705f501ae2bb85eb0c0e1dcc3878081015612247208e4b05d2237c21983aa80c727bc58091d71ccd017e2608030809302044a4805d019a012404a8a3b03f6017c2458a0300c62e1202fca3b03f60d02024c049009e15dc02e864d0eda1b34035806f01f6017c506406f8006131c312804f03b2191c16f8c1b049a28ea035c0490aee013c26381d90c8e0b7c03580fb183601ec1a2838705ce424c82684cb088e145a035c0490aee19343b686cd009e017480589b700bf430c155404f8006131c0ec864705be011c02f8f95010e3da47a0804f0d7a08248354049800615dc32382df00ba238c03580471e8200c4506864d19de1db436686dd00920d62035c577147607ec5c28a0c80c715d4066404185360bbc3674031965224f40188083159500e623c84da8063018c49c803900c6010424b86430062043c03c88fb121e053449d4041808224fa031c0410072018c3218b2e80c7000c01c806320ae3182031c041007200c40318a751436125c4e38a6f021e0434538406380c62ca401c8497021e0a24037806b12be255c5e7899880df221c44a8bcf11a901ae01c8497021e01ac1c1814d136501ae4fe8aef163a040419440418062020201ccb25007200c40358a1b113e04ec5314039964a01ac01c887912be04ec4c5403980d62c9446b81bb00de010401c8a4280830bac3d38071063a0102038c577165d01be0dd8a4114660a7417583830f4e1b3c08081fb16124c24577406b964a235c4ff8063006201ac539829b006206ec17791e1024e490403887810d9e03f437686ef0dd2134c0fd86d91f0e32648fd85970b52169c0f380b9018e01bc03b82db04aa095c119829680ef24e4984893a80d700c44b2898d245d018e0188081165d011e00181048073075c51a4031807200c45958031007224fc0188039159a00c401c899d11b201041748b2714022bcc9158b0c80830404579403980ba00e42bb80468073010401c82e90125011e51d81fb12f22e144ef40418aee023402e403993f615dc4cb829b01c100c6036849700ba2ca403980cd006200e415b806d08ee2124020846104161b4446a92cf13f901062198b1d22b63eea01cc2b715da2b84424820b15dd00c603980cd00ba23444fc8af701c62c1a00dc6cb0d9a3e1c3758ed10c7d006628f80768007000c0988633003611dc316812b0032146c0724019806200e400d80190c66179c31a862d0bca0f241da9237167e322c5d2885d0311000e01c80190bce179400183c9076a48dc06140038032000c62c8c2d0b5e3132018c039003611dc319862d00820f24090811d0a3600c2020c0190072006c23b85e70b96171c2f28121023a315c0e48b3f1f4a026201cc039202a179c2f2935f156a057c09580cd003618cc2f386350c5a179463d8189072e06b46458adb1ab21b7a01cc0cd0036179c2f28039031a4d7c55a8c7b0742328201cc019019a006c2f385e526be48dc2b88c8b0736328200dc5e70bca00e42c6803900360f2c0908c508073006400180410072011c6554039878e00640488019077200e2020c01b0246179c2f2806a8037179c2f280410036018c035cab51951018e9af801b8032010465580031872018c1e4801a80c7010400c8cab0006011e61c85ad1951010602080190bce17940238063246e01ac59f80190123000c04840c3967e315a048ccb3187e16bc650406b81aa14145f5406387964d7a023c041000618cc2f386350bca0ee48bd919f0e0a14141fc81351426) (ReplayFast.packedGroup 6 0x4a4003805d00da11dc04b8b1d00e648a457b409d81f2001c036813302b101ce07c80db00e601b423b826102761b4404e8c8f1f8d027607c8073000e01b423b832d013a27b209dc0f900da11dc3a5924a81b703e40e88007027604a406d82df0c8a0504000930b00e601b423b826102ca2c740c4877a82cb03e409d80db05be19140038141038e07440948001261605941588884838f001c0e88883012e22fa09dc0f901b60b7c0398129000e0174036847702022bdc09d832d160104ee07c80070c8a2c740b289e881b7017406d810102760b6407c80070c8a24b40b288f681b703e4094807303a201b423b80db10d60cb4437413b83a221a407c812915ee24a409d890281b7001c0e88872800f03e415081c701b62124003820104c204a4599420181f2439c0368477025a0512003c0f900ba071c42481d1000e0b84100810115ee04ec517420181f2074442488e2838f03e442481d100ba071c57e810111c5071e07c81c7064e03e442482010252280a100c0f900ba2124312806d08ee191486382010da21cb4231844f065e25041958ace865f03e482b920b1265071e07c8849038e1d34366872701f201740368477218e0aa48f289ea838f03e442482a104c201b423b84f701f2133c0e3805f15b10cae02f808c864f04a457b408f811e2bda170c08900b9036e07c806d0266036a0acc15904390a3e66b8d4281b703e409480f90c8a3a0c80d8af905be036c19341d183a20a3a165c0dd21a90a3e07c832f05c2191419886e501f20b843228331066e0a3c197832b00da04b46ac805b0666062c65182cb04710cde07c812900fa03e417086450ee90cce6ac9286865f01cc07c432d89a209847dd432189aa133c463431f829e4b4a18ec5f705360bbc02082231a0d069e07c85ff0eca148c33183ad0ace069c8ed431981f217fc2be90290cc50c5e10e821b01621a6a18acdc31e3e11b478d431180023aac89b846d068d0bee980807a85eb134458e42f3963a07044f942ed963a134450242eb96163a7c89b831485d3133423c91d71e3d0b262378b1c858b03e403683010ebe49cc58742c1a1aa052c50242b98476243215ac0f900da49cc3af87cb04763c02155c23b09f906d60da8228853f417c6f3429d83fa1a5214cc2451dfd07f6058900683cf21040fe415f8202057a0e2cf9f03d241220aac1f50eb600c203fc05f05b6095c042807f02aa071405b81e703e90a5601482a31fc607ac7a7932280eb3ccc03a8a1c83fb1454188822883870b748a482d2831b053c0df81fc83131644473415f889e119a027c1c30cd1001e027812902be001c262818c800f001c14a864700dd001e027812905be001a0afc129052a0a640af818900b90a660278129000d0a562e8836f01f1013e07d804f255a12546ac404fa55a0f640278295087a4aba14acd5925590a468e38e8108950a362b98a0a8517367c24f8dbe850f0e4c21a40cd87520332142c37501990a061bb80cc84f70dcc0664277872a0332138c39b019909be1d380cc84cb0e7c06642618866033212ac397019909361d280cc848b0de4066423b88fe0332118c485019908a624e84ea8417127422e41ff893a403a0aec49d02b900c625b803083fb12e401841f5897600c20f7c4bd0061079e1ed803082a7054c01841e3896600c20ecc4ad0061075e1ee803083ab137c01841cf896200c20e4c4af006105560aa8030829f053c01841c588b600c20dfc4c3006106de264836c835b02ec13741a380a60b120cfc2db1d2d0666080874e831304040cc416b8312067c0b58dd6833f15046f04189866e375c2368f6282d7428423685431ec1058671186171c8905461e684ab019903fe1dc8b9c81af305c06b40f982d603e40c4816100ba03fc0cf832902a1001e0038876833f001c8484199800e2b020c6c007116d06260038a8282d7001c5824151800e2c8207cc00702a203e40b58b3a81f3001c07f80f882d7001c0b582e9168103e6474818901f229320c4c00715be001c0c4815101062d020c4c007160a18940a8816b02be2cec1a8805c82d7001c56f4161800e28420a8c007129d040e96786cd047503fe003829481f304ec59040f5a37200c2071c5911679031e02084f11ef502ae06081a2813735643728150811332dc4644063a34e42cc07a4049a34e42cc47840198512245200bc28911e5001e00380190092005c0fd85770bd60174303876d0d9a2e1415689ef13ce0404041888e802f15fc00b4049800e006402480630a46026c07c81fb23de0d4c02e4063802e07ec0c440198032253400c80890092001c041806311ce0d6c59b4019811202ac0248007018e020c031805d0032291c6a28a06818f23fc6a28906811302ac00385770c9a1db436680888157001c2bb80e3018e020c05581fb13ce2e1402e40c78aee0124326876d0d9a031c02e835d003315dc326876b0daa3e1c2f58487243a489408180ff111e239c2c88f8304220a6c0e781fd00320a1a071c04903a9031e497800700c6020c55f406380c627ba04ed0c7130d018e2bb80490c9a1dcc3a3876b0daa1db43668af70bd6018c02e88c11602170428f852103ae469c0ff829f04220a1a044c0ab03f60d52040c0a90c4a0b22024c081011201242bb809d120e0174251900a813b0224003862505b23e3c4934089809215dc326876d0d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4e541a7800e0a4a0d1c58301f1068630b80f8832b187c07c41678c3a03e20a2c007122504ee003890a81ef001c48b40c1800e272202ac007178d009e07c8091004e160c07b8f9d01f2059c6c7813b1ad603dc0488027007605143088b79005200b403881e903d6357c6b1805507760f140988b971b16361c6a68d93135603040ca8413053d059e07c80f70122009c2c18043041203e404880270776362c206816720f603dc2c081e103d6358c6a785991b2d059e09d8d6b01ee04f46af825d007604c46a680c10122009c1dd8d8b00ae06840c881211a6103de07b8d6b027703e40038091004e16042c18fa701c6365a07bc0f91aae02440138581007605141108d5f07760f1410f8d8b1b0e358c12d81310242353469880c1260a064423780f71b2d04a600390be820b0b8c037402781f23654048810522fa04ec0038d950076009c5b2919b051a46d46af8d7f02420abc6984105818e017408281671b2613440948d6b004e001c53b8329140504a60948d9482cf001c6ca81fd186e0a5c09dc5b31ad5041600380f900ba36540948d6b004e04146c9809116ca3d5453484e922fa052c146410581f2365404881291ad6009c082813b1a9a13c424c8d90827704c401d4105961e15cc0824129844a089c6af813d1aad041608280f8812302446ca8129181635ac0b28d5f039a04ea0b2c0f91812029c02281f1043a15f43dc4159981202a436d412981f200ec0488d95028a361c12a8d8b0702357c0948d6b04ba3564007805502b204c402d81211a9a029c0548d31032205941a18d8f02ce2d2c6cb4167882219420b2c0f9012236540a28d8700b602a412a83891b15056607c81291ad602446ca81451b0e09546c583811abe010c09dc2211aad04a607c80071b0e02446ca814504aa362c5d780211eaa0e22048c03b027604a40488d6b000e3d5436d41298076362c1328128812300ec048813b9b0e0934094c1351b2102467d885ad1b2d009e07c8007004e17fc29180910ac609d48cb4091800e1b12013c00705fa36540138b79232e1b1406982931eaa09d41398d5f2556365c6bf8543012243c40118a1c812303e429a85df0ba602448ea4107800e297a067c0f911c64c2447340c781f2031c57b80f3018e2bdc03988bd01f2001c0398a61019e0c2c17781c1117d033e07c80f30245031e0638107000e03e4530805d019e0bbc5b681fb0251033e0678122820f001c53089eb05de136c57240c7800e01745308107018e07ec09d8afc828301cc45e413b800e03e453082ef02534c240038a6106ca2c02083c107024701cc441410793d6033e4ed808311ed0256003810680db001c5344069825600ea028c00712cd013e82b8510807703e401d804f1e26001c0288e5f044e088c75d86c50001014607c803b00da16043b283b9027a03e401d8581034e3ce48cc85ff00a201a462785670bba0252036c0511fd203e401d806d1e26160c88080011b763ce424c8f0f02463c445d48eff08de033a091c0011b7611b4067cb1d042227da036c0f9000e00ec2b6875700a23fa48808001044a3aec7d38b651eaa3c548da84e90a86393c1768f1080a303e401d8c9500a23c4c03691010002033c1128eba819f03e4003803b192a1264028806d2202000430f85d71e260a4c7d3824116ca3c5416a8bf10a862874774406d81f200ec0288f13192a397c113822300da3aea028c0f90076013e2c18c950b32038c78a403b819e0504094815900760c641c78eff00020154091812d1ab204cc09d8dbb1aea344c05e8e271d76037c019819104ba0144027827b050a08fa028c129024636ec0998e27025a35d46ac8d1302b200041078c22809f09f414081a2807705640008055019e04a40288f391dee0e2477f8335024604b46ac8133008636ec6ba8d131c4e082406f803b21020784027415981f2033c09481e9092e085c1ea80b1016a09fc2748892819f033c09d8eba819f03e40038159019e4c2472f822704420594789800100320e0414c416581f2033c9848e5f05060884000821f2579056607c80070252033c534849708ee0a2475d8293000e29a41448ac91626020c27e88cc819f056407c80070252125c6ac81331c4e033c4918ddd008a33243dc92931a71056672f813b1d76356412893070442000209dc13b1ab2344a09dc0070252048c0968133232e1b146dd8d751c4e09cc7278c22825303e400381290bfe434c30e86311ab2026c65880f9000e04a486985ff21b23c3c149894105723aea04dc09b040d04a609482f90002056409d8e5e82b304a41c7814181522d5a09dc13b01a6088475d413b825231e402d41299dfe3c3c1328255000e3c4c77b8c0b1d76161c0b385330442000410f81ab0485049e01680cc81b7001c8e3805a819b49c411a865c813b001c16d9271060d01ce039809d000e298457b812713dd025e1448096813b02744aa80f9000e2984177809d130a0c2c0e08986813b01cc4f7809d000e03e4530814b09aa415c265829b05de17d432184970a22145421781b921de341c18e86ed0dd2084436c870d05662bec64c917d08e2033204ec0f90616001c530828923ae495204bc261055501ce0038a6115ca27a44c180f905122db40a681fb26122c72003c0f9056e001a036d19b0001001e00389f701f2001c0948073140d001e07c809d01b6) (ReplayFast.packedGroup 6 0x35400780c901a233e403882bb0156024401480a5005a007c012927101f2349c11d869b19ba4b0c347905b0d3233ac00a8d2304aa347c82e853302ca31ac0fc8281187a3462007c0a501a2032406a807101561a6c014802d003e009493880f90522014c03a800f00ae09c427a823b19b6017457b819126c24b0a055c029014a034406a802d003e009493880f902160cc415e405380ea00a405280d101aa01c4016801f004a49c407c805300ae13d411d8271027e005406480ab20ba1fe42998c6b03e2059482981f9056e495c0658d2f1b5205a498540cb8322032c0bf8189187a34f2055cdcd1b0a06440d6407580a60354055833100e902ae02980570052029406880d500e200b400f802524e203e400a80c901a602e4053905d0a6631ac0b281f9046a01f408580ab1ada3b146868db102d2420461e88991bf502ae13083a080af005406980d1005a015c7228e1b04ee38fc82e853302ca382c1108e1280af00b409f82711c76385c82e85331c0e05941108e0e80a7034400a80d300a6015c09f82711c7605941584057802a032406980d1017200b47228e1b1b4633ec02b8277080e097c0ce8e3f032e417429986692342382a029c0d3019200a405280d101aa01c4016801f004a49c407c82e7057a042c00a80e700a609dc05c813702ca0332029cdd31a4a3634767805302d20c340558431053d039e09f827109ea039a07cc3330c6e4d0c19540e783260b9c014801f0476017457b82bd021603e40e680e702ca36120e6caf7032603e40738d691aba0c3415780c081cf064c0d68101269e34245ba80e681f3336c8b18d2e819b03346998cdf1ba603e46d840cd80a607347368d611a06033474441cd855e07346928c231b1907361578269032609dc203813703e60b0c0e68d2d044235b2158c13f04e238ec70b8e0f039a088470342818192034c06a81f71a02349c6858cdd055e0c3413d8231018107de06a8091003e05a40fb823b1eb233d41408057015508ee0b8823b15ed07de06980d503ed08fe6ed8dd104aa373a0fbc19302fe458c6ed8daf04620c3413d4189831207dc11f8e3104e238d211fc17f22c613d46e341f79b0209c46be41899a2e09c468d4071814a029c11f801501aa02a4016807103e241741c4834500e904de7a58d891e8e3b2c71f8d2101f3015c066c40702d202aa03ac0751e563ccc13b8f2680eb04dc79482551e4901c60668121002a00a40958071014a029c11f80c901aa0344054802d0716168403a8a9f066603cc3fc934307520d2c07c813701223ca49978f24826f04fc1388f2281f3062479e4075814e087405485a1014a08fc274806924e60cb41ce823100ea3d7c27980f8819b007c03880d501a202a4052802d0052059c1c48117054204dc08580f309d20eaa038c0150192034c31882b7059a01c4040c373129101c606a8015056e034c31880c9059a0294053823f043a01c40e68cd507463962038c709124d00560fb80c901aa034405480a5014e00b40908331002a0e941c585a1043a05443fc8a3f00e22a7c274816a80e30cc404080a9005a18bc15883fd00e2453c0ec816a802b0e9400f8331005a0094066927101aa034405480a5014e0e2c0a887f9147e0dd43188a9f09d225140308014852709ec080829283ef035406880a9014a029c016802905da0b9415c8195071213a431885d702a2045c82e81f7060e0eaa0b5c31306860d640b58e8a8757408c15a806887531d743cf82710fe90e9e31b829500bd0e9615080250052007c29480a9014e00b41c4859f0ac10e8e0a1823106590a4605490b682c301cc45f4069849a0d6c22c82f2804f01a40134007800e0a4207cc16101f1098e00382628387001c0e14075800e01d2040c00701010e860038910802f001c00b4185800e061200cc00700310e7e00390ba873b001c3e54325800e0c9201bc03701f10c6e003831a86c7001c1b140ef81de03e21cdc0071219043e08780f8845b08b407c40d9800e03621ccc7f101f106960d280f88337066c07c4143828603e20bcc00702f10e5e00391b48097012c07c4395800e17ca1c9d0d901f10e1e86680f88703001c7aa437d800e352a1bcc00714ad0dde0038b64833f001c0cf4375800e31721b9d0d301f10dbe0038f9686db186c07c40ad800e02b21b5c0071fb10d9e003906e86bb001c740435b800e1f421acc0070ebd0c1e003830686ab001c50a40f381e603e21a9ce5101f10d466fc80f88697001c4484349800e32321a3c49301f10d160038a1e8687001c50e4341800e240219fc007232d0cf60039178866f001c7d34335a61203e2199d30d01f10cc600391c6865f432c07c432d800e26ba195c0070c250ca68ee80f8864f198c07c431da40203e2185c9a701f10c0600391d885ff3eac07c42fd996a03e217cd09d01f10bb631080f885cb1d9407c42e1800e0b9216fc49901f10b6624b80f885733edc07c42b78c2a03e2159c64301f10ac630780f88557183407c42a18bfe03e214fc00711410a660038a78852f001c53f4293800e2292142c00715010a0e00389ce84fb001c4e0427b800e298213ac00714b1096e00388a2849b001c18041df800e077a121c00714ed09060038296847f001c17f4227800e25a210bc00714f5083e00388a68403001c53e41f18afa03e20e8c58101f1071e00389cc8357)) (q (ReplayFast.packedGroup 6 0x14c00f8059165a02a41af820903d60b3487983ef0b3202bc126807119e63bba057c1eb0cba0a5404a807a8153007c0208059165a029600f80130b32037456e4059832a174c15c862f003e054429a930107f22b62020c04300a6007c0d183bb07920f140c28f39233208240f580410c4e18bc31882b3055603f4166809b019201641fc87331ece082c0f181d9057e1664126806781524a8202cc03b0026007c008808b041616640628ec3019a3c7c05281fd0392070a020c04300a6068c10481eb078a0f241dd80590082421c0338637098a4032033c0530792010c02c83bb078a010484384ed02ce17442ea81a3041207ac0f681e10076466479c818500ee146c7a88511017a100403380b70452096405782bb05b60b5455781cf0ab21fec143871f20f62f9c75085af1d3502be97a8154813b3bac0578ee680cf061405a842b013a0292020c1670ba2014c0d1820903d600ec8cc8f39030a026c02080b501660d7404e811700ce01dc200802506aa02be6888ee502e636da033c01f2682166456c83f100be43a421640418136014c0d1820903d6466479c801f00824d0403384c907e2017c1d3810b02ba43a412681490b3202a66bb845f065a00b2033d3410c6e061400f900d02f60afc2cc80a48083059c2e885d500a6068c10481eb03da466479c81fb00ee100400883cf001a01ec020824d06aa3acc0668eec8083100416d82d5155e1fac09c82e700ce3fc40dc806d13ba01044bb40a5849a0d5466140678136014c01d81a30026000400f811709d230ac27a80ae80b30164029c01f1ab2019c00a82b305da161c029819b20ae41f45ab86c7014a02a4114805680cf043437287c702ce0ae42e9817c803f0a8417281d102ce04340b4401380264c1c0ba801f05420dcc0b382792091007e0098175260e019c10d867f2202099c9828317003e412409382b902f204dc0ab8eea82f33b9c0abc3450346356209bc157026e35620abcef102ae370a0bac37707022d32009d30703960a841b981670c62004c0e2416b89ea388422f8d4682d30a8417281d102ce0acc00a415984e2095401d90151d69055e23783588223055c04d82b9032a18bc2ea800d084e4bdc08840c5800200540ab809b018a0ebc012854702232c7459b847923ad03162d78e9b1d6a0444117401182b20044841901f109e3d147844011813600540ab802502b205a401d80c5080e05d40bc800104ba05fc61b80a31e1a0a74211816b09d200440d98dc282ff166478f417982f207f413f8f1e82f3055c10e41758076026c00a8157004a05642d7816882d7026c7158e2503fa108c273858b09d237ac70f81b31b4208742378767000105a675c8ebf084630dc841829d0146162c274803b1c2a3b0c75981b304da00446d64159804a00540ab809b08d62c7406680f90076407c60982a481f313bc56240cd804a026c23580f8804b005475b8025007603340abc1d105c9033680f8c131e0e0f242d68f04804b3adc00a85b70b5e3c1478381d10b31005604d8025088600ec1378271000a03348538159002a3adc27a828904e9033604d8025088600ec137800504e204fc7798eb50aa216bc06640259ab2026c012816b02ae09c40b48213007505ae382869282d33564138825504ca00ec77d8ef91d6a0354363846b08960e6c20c907d07fd055e04d8eb7047603e6144806c804b026c80a87c3007602a40688c370db6005427a823b004a2c3a04dc0f905420b940b3862f0136055c0ba8ced0075055e07c82e503a20a840b3810d8702034c3728d590729026e04d80d30679026e07c82e50aa6000415081670c6207441b98ebd0136088473040f981f23c5c61b81fd0146090408691d2826f068c071410d986e07f4120936917ea43e45b581b3142e08746de828281f303e42cc84cb067e09cc7e740f981f2166409b821f1d7a006409e8251209200fc08682b8826f3af40008cd5044a010c78c810d970e474a07cc5991aa903a626584d520ae039e159851481bf091478040db84c205e2066cf1b027e3bf2065c4f51c5502e61ae81b48157098414c40a383fa1672048cf070c763b9a03acef1062a0d62038c2b902860d641a1832d08f23c6c78085411e3100a6126816a804b01146ac87c30f8e01c41b985330152139401480a70432015c01d8001004a1f0c05484e51ab2034405281bd18fa0b8c16d82b507560d6c985811b1fd2339a038c029032a174c06d8537040a0ae43188253032a174c29b85d706e602a42728029014e08642d180a3255209ac7f48cd9062603a46f9910302ae063456e8e8b09aa0de202bc5130262014e06882b305da059c8538b5718c500b613d8073225222fa014c00f1fdd00960128eb704e23af2012c39b04763c5c26883a0802b38a41388e22801f005406980d501a200b40078291004a39247218e1904aa38f482e853302ca38241108e10804b0a4406a80710156003c04880530066007c05380a501a21a6c014802d004a49c407c82bb017207840fb816900ae3ccc67a8ddb0ce23a9c61e8e031132307a02bc05301aa01c4055800f012205a41488033003e005405280d10d3600a4016802524e203e411d8057047e064406f92c3035a1a3c1188b9880af05a401d82b7005a007c0129271005241743fc853302ca31ac0f8925703f205fc11a810d1b55014e01680a90712) (q (ReplayFast.packedGroup 6 0x46464888b2456236a007c2d90005003677282771dcd000e007800d05da068c0018948801b003c00683c90136003c00f800d0572065431885d7002600541b8846b00460004008841d012a2fd40518a2d036600a2008c011003e000c03280191d7d008e009809b002a11ac237801f043a0c5c0fe8dbe802b06542eb82b90c62007c00a821d043619fc133930517da07f46ef8091068a3cb200ac0150002008c1128f048047007c08a800c802b004400f80150019004e008801f001a000c58e839b1d82004c00ac1151d6d004e008801f0a8a150400093051d85003e008800f0029004600181a6801f003c00181a7003e00440098023048a0062011c0030735004e0ac8ebc8023000c00681a7003e4cdc008839b1d6d0046006801f266e3c0c78082b302ce175423680e909aa36e42868fe90061003e00685090a020692006c00301020034001800f034e0052007c00d000600445ab8d35202e30ec021800f005d004600682ed0b0e000c0d380111d7a33541cd801904ce037a008c03b001a0044138813f00263bcc5ce805680270bb4006803d212e059400040119cc209c409f8e5d2032396a006c00d05da068c00980110055004e001893280230acc26584d5009d003601d80230006069c04d8013034603bc0ca8011004a174c18283cf001a04f4000859901ba006475f81111d85004e009802b800623f491781448047000c0d3826700460e4480b83bb2669008e213835d0046068c0ca85d3165a14d2011c09b000623f40a2894105de13bc77640138006026c2778940801b11ac07c400380a6007c009800d06ee0e0419b80d3072e452c0018023005600a432e85d70546059c0ca839503463e72015c00d00a60e0400f8b490776045402c4029800200a41a180dd03460d12014cdb725ae3b9c1648eea8047000c00680d307020ddc8a583970026000408d8fe9023a045c0c08a2100460d2c74e8e1f1ae2344405d80331021000e00680d300a60e041bb914b072e0cfc00f8337002600fc12580351f9e0104001811b21fe04747f481171aee0b4c015839100520f241e292a108be2bdc1968e3280530ae406e862f163a0d0c8e68030800700341bb8381067e092c01a80d322960e5c00f83370026000c6058b2d032a00a42eb865c8007014c00680d3007e0ddc1c0833f049600d4020801f04920d44025819500ce059c399862703be2f24001810a80cf014c006824906a2012c0ca83bb01a600fc1bb8381067e092c01a8041072e007c19b8fcf2296004c0009077269600ec05282d300d213bc175404b801a007c19b8377072e0e0419f824b006a034c8a585d70cba038c03a404185fe0c2c045403583fa08a4159839320ae0422006c05300260034056804107920f1403382b302ce17442eb85d3006a0c2c19784c500960d847de811d024a06a41fc82472026108c0fc92b10452075c017403580ce0acc276805300820f2401d83c50776068c006806b017a41f4128851b1ea214440688e9100de00d408e809c806b00ec0298013000201c434a87fb050e00d438e407184660d12037c35d21b500d601a82f105ee09f2035c2b3019200fc843808a80cf014c02083bb0346019c0358011004a0f3c03c80c9007e022c052807100de43a40df81f480df0f3c04d81ef00de0a2a038c053008201e401f806b0192022c05282e3077600441e783c9078a068c00680ad003e046c08e86bb0c5e06fc0b390e9143201c203cc0530082068c03583bb00220f3c033809b079200ec006907d00f2046c7f4811d030207d451090e911b60c840654079804a007c2cc809b041a01be2378ac680d7014c02083c507920034035907d080101ae029804100ce026c1e4803b078a0eec0d1800d015a004c000801f007e01ac0428247012601e411980a900de01fc02e824305820c44587407f89de0ba489b8b1c80df189402f803107f201bc0a981d700fd02a6874809500be0fe427381d724e901e604d824d00f1024e00f8598810b026c00f824f05b61664126801f00f304dc0bc406b807e019c04d805300820f2401d83c50776068c0068013023604747f4806b0bae0aac03c82d5049a39641ad816b065901e62e985d11fd202b400f824700de0fc402f834d21d201c60a4859921d2175c7f4809b00f206c4168807080f343a42eb809b06920cac038cd77058a117c1748af680d702b400f81670c4e18bc82483f900f22744038852d00d501c604d80f1197a00bc08b81d703664a846bb845f15ee0ba457240678136014c02083c900760f141dd800d015a007c00985d50bb617742f081670c5e18c48248257019200fc03883f90e6603944e88085049a024c054931900cd02a6126809b17920a7495080691aee13bc22f8b0b0245024e049810a810b412431885e10466021411a831b064a03b45e44071801a17540b3863104ae00fc06490490bc2026c0298041079200ec1e283bb015a004c00f8025011601c411982350b32029416b819f05ce0d745eb8183041a13d423782f2814b3fa44768177179101c6012809b049a17540b38599026e396408d9319023a050c6a8832c808300340099334801b014c00f801300820ae40ca82ed0c5e18c42ea85d70ba602a408a9015262207ac16680a521e62a9c21b80af001a1664126807100f60b2c77640a980820ae431881950bae175431782ed0086) (ReplayFast.packedGroup 6 0x3b8c11b8ad3155d0066507801585de0a1400291010ae616440b7400380ba00140fd8003004a004e5b682968007008400a801900ba00140fd80830026000c19c40258042006400a805d13c606ac11589b68027020c00940218032017400281fb040e30ec69a80490d96000c7c382a10a4603ac10281e9025e163c7c5863e80330d041a2801501060d5200ac00100ba00140fd80630d9a1bac00a835b06963b7c1cf4015800a07ec02e80630006000436686eb0d963e1c12680150c7e16942d485a71d8e0c3c79b836f06d647bc14b40158bee431414140038d963e1c834805d000a07ec001863f0bee26e41bd81c680071b3437580248003000426289e70002000c262804480070e641508001098a01044f3400180020acc02e800503f6005404683990bd20a842ea82d9049a000c00c401587321744159807703a60b8c00a818a80330acc03186cb1f0e190483484cb163a008422c84d505f5000e1cc85d3065a0d6400c806306961b44396815f23da0d12000c00503f6000402e800300c61b3437582b30732174410382e1176204ec1aa90c4800700141cc82070ba6074c26382d905664c5429a400185b20acc00280010006131c0e9804d03ce053a001c00507320a84173805d03f6000c01591a7055a0d8c8948022805717a415086cb0d9a3e1c375863f004b43141804001800a0e6480b8043204a081c2e982d905662abc31b80010a69000e1cc82a1000600da00dc523021e18c43be80eb204a0b3a004c005064e0d1c19d8009002500661cc85d106a5004e1018327068e0cec01d8368801347bc1c340058012006400280610ae62ac456e40058032004c0028009006a0a342fb829b00360a9c86282231775006600980090512169492a80248027004c67b801305420e6413d80050012090c03685b10071004e0028013035607041004013800a00240308573156201040e34005801200ac002857305090016004802b04f600641508005073233dc1a281ab048601b4009922b04b603ec825837c805700242b982ef141e009667b8a0c80330064177857312b233dc4ad40198ae6014467b822680130174004802b068a0024173802b004a0e642eb82b3003202b4023911f0cba08cc017803305b2001460b833f20fa039a019c2d9035e00cc0ea841d084e4c8c050815080670b6415980b70452076c82b84410d82146a017c0f305fe0c7c0a3802e803300ac4a44009805600941598009098a0064126808d129100661cc85d105420acc01e8047013200cc4718101002a360a004c02b004a0e641508009003239940258e8504423b1c19b803e80974c1401f401985b20acc126833100aa0d7416d8005002a006407381e721b605b46674019898e035a004c39905424abc00a80050ba21664004831d003200fe0718f428033093416382dd051e21c2004c39905424abc2cc8019002a001416c9057007a02e40718008807b069c0948ec68057009416c82b305f90096012803f007a00ac19a80830082011617781068083070456e402b80ba009401e82e3007e0a5c5998ad905de052c81984c9010e3b641b384cb005630f40c3403d80ba00fc012803d128205147bc814a807b251401e80f6807f2834012803f0106279a01fc07d050609340d382891f123b1a01ec14b0996133c29b853d037e03d42ee852700f601149494025804a0174503803d007e0a7a01ecaf700ba4b3c36586cd1f0e1bac01e8edb048500f619a821722c22cda012c05d004a09ec0918073007d009602e8025007a223c01fc2ef06ca033a01ec05d041e0096080802500da48ac1414025820200948f089f680770a840f2403784f6048c0a68160806b2684894805080670934196859923ae3d0a009c101002500c61308274805f1074114402b86123cea014c2b3008d00067b580008043047c000401d85f2000200cc121000100560958000802304d4000400f856e0002006c1a100010016098800080070a2413d400180060b7c0068001000a003c00180150a4607c400883190a6a02d413f8c35065100564a08acf2066000a008c3350ec20c62006c005001e005400182610076110c0ee81331ab204b480a802a8003000c007800505be04b40998d59070a003405380d301aa087401d80010022038481185a3007609841ad8cc2802309840b18ad0801b35640c087c300b600841c6801101623a0c1bf81470056003401d401180b6418c00e87c316ae35641c281810022006405a802b00520b8c83e818a80573d248c34029888600a401d40198302112c01d8ddd0032062c1718028801b0d54006402984c2248200cc1bf20fa00dc0ff40118702069c8a5823902090016001812d0022003c00a8061005200ac001847700320014000803b04c2017457b930b005e35cc13b8de913a900be00180ff071e41641ae8d7680570a841b6852303e2189c11e8d788053004400a8061000600a40f88356805303ec007801500c2006400080050076098402e8af702024c2a002c00f0022005400c836f01b23a0c22193371ab20014676901501aa1b1c5c38637013e017c29d801d06ba4c8c2ef8e5905a2098a012c1bb0331008e4ad81011119007e0a582928033087410d80a71fdd005616f80028023000c16f805d001e050400881010112044c047825b09a248ba008c0111666004c4fa80970355004e915810300d9)))) (q (q (ReplayFast.packedGroup 4 0x2b6400d81b714910026004822c803b0024636401b8012038200bc00924ad0056004808c8027238c0a0829700ba283496786cd0dd63b6a000c0010041003e00e818e800300540078013010609f4000800d01060014171827b0a7e08440ad80bf06a600c42218e8f046209d2009c021001e006c02e80150b2200040068005042209ec29f8017023216640098e92802f09ec2c880010ada001410885fb03820d2c00c8101259e1d646ce80168043005414b401b85060056007801b002a008404180010ada46ac4f34021800215b48d5888e803701740078015000a0a2400c86eb1dbe053400489e7140e0e0c02389ba8033002403981010d9a1c9c96782a92182170c23189e7046226ec0238a06802f152c2a685bf08c609542334015800615b48d58a0c801f003c07b401382e201b2007cb6111fd00260078002800b068c0004003800a000402e81fb00262834000c0030c4a000402e8005002a002480b8021002e0064173801b05be0e1a00ccd351876148c15081fb0efa0c9c075834f018604bc2c78019218a49742de86ea803309ec00c80c080430054004805d000a07ec5b680f680330854036401580ba00140fd801500322db40e082848033283c00a91290505005600a8283003216442b9801505ce000c002828911fe0b6c101859913ce) (ReplayFast.packedGroup 3 0x281400b82610035007e00a80070026000c0f8800106862cdc009800303e2000400f80ab09b62c7200fc013000607c402e800105ea052a00ac013000607c40008014800f004c00181f10002001c00ac23b1639001e00a8006802f0a240e340158026000c0f8800105120a12003c013000607c4006805d0002005c00a81dd06de3a0c0038c131d8a3b8431d8bf51db9005e009800303e2000405580db003e005c56e401f80020174016801f0046169c191401f8b4e495200ac00303e200340638ed7004e069c19b805507020ddc0808f731e66005431d8f6f09c606fc00f888c80373b141b78f328027004c02e82971292)) (q (ReplayFast.packedGroup 2 0x2792006c013000607c400089250017004c005800303e200044a6400b800e131402e8013000607c40068001002a002c0148083003a0d0c12690c5163a0c0c37586ed0dd205c479580190db23e1c4468c9908e2400a00ac013000607c4000816101062af2003c013000607c40068001000e0d0c1268015003e) (q (ReplayFast.packedGroup 1 0x240008b3c800b0014001c013000607c40008285000e004c00181f100ba0004005800f002a00341a988b305de006495f40158016004c00181f10002) (ReplayFast.packedGroup 0 0x88003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31282 : (runProg 6 (evenMask 217) (s31282,get4 s31282 0) p31282).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s31282 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4379 u38 38),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z897,(R Z5486 u91 91),Z897,Z897⟩,⟨(R Z1976 u118 118),Z6408,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7360 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4955 u38 38) u91 91),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R Z5643 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2248,Z6636,Z2248,Z2248⟩,⟨Z3395,Z7598,Z3395,Z3395⟩⟩,⟨⟨Z459,(R Z5222 u22 22),Z459,Z459⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5779 u53 53) u106 106) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2482,Z6966,Z2482,Z2482⟩,⟨Z3642,(R Z7750 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z699,(R (R Z5371 u38 38) u90 90),Z699,Z699⟩,⟨Z1789,Z6164,Z1789,Z1789⟩,⟨Z2700,Z7141,Z2700,Z2700⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4455 u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),Z5516,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2016 71),Z6472,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3123,(R Z7445 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z317 7),Z4984,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5674 u50 50) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6682,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,(R Z7651 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z5261 u22 22) u38 38),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1649,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1649,Z1649⟩,⟨(R u57 Z2522 57),Z7012,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3691,(R Z7768 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5403 u50 50) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z6222,Z1829,Z1829⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7192 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4093⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4584 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1103,(R (R Z5562 u53 53) u117 117),Z1103,Z1103⟩,⟨Z2074,Z6532,Z2074,Z2074⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7465,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5017 u53 53) u106 106) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5715 u38 38) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6889,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,(R Z7695 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z621,(R (R Z5292 u22 22) u50 50),Z621,Z621⟩,⟨(R u65 Z1695 65),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z7064,Z2619,Z2619⟩,⟨Z3737,Z7795,Z3737,Z3737⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5432 u38 38) u91 91),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1858,Z6288,Z1858,Z1858⟩,⟨(R u57 Z2946 57),(R Z7255 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4704,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6580,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3333,(R Z7527 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),(R (R Z5753 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6919,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3595,Z7729,Z3595,Z3595⟩⟩,⟨⟨Z652,(R (R (R Z5336 u53 53) u90 90) u117 117),Z652,Z652⟩,⟨Z1751,Z6100,Z1751,Z1751⟩,⟨Z2660,Z7103,Z2660,Z2660⟩,⟨Z3829,Z7828,Z3829,Z3829⟩⟩,⟨⟨Z811,(R (R Z5457 u38 38) u91 91),Z811,Z811⟩,⟨(R Z1920 u117 117),Z6338,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z7288,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4291 u50 50) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4393,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5492 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6424,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7406,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z294,(R Z4959 u91 91),Z294,Z294⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5658 u38 38),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2256,Z6644,Z2256,Z2256⟩,⟨Z3417,Z7614,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z477 76),(R Z5235 u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5790 u50 50) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2489,Z6985,Z2489,Z2489⟩,⟨Z3649,(R Z7756 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z703,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z703,Z703⟩,⟨(R (R Z1813 u67 67) u107 107),Z6180,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R Z2716 u84 84),Z7148,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4487,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z5528 u53 53) u117 117),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u71 Z2022 71),Z6488,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3198 126),(R Z7449 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4991 u38 38),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5683 u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6694,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,Z7680,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1654,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1654,Z1654⟩,⟨(R u121 Z2547 121),Z7036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7777,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1843 u4 4),Z6232,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7220,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R (R Z5573 u50 50) u53 53) u117 117),Z1114,Z1114⟩,⟨(R Z2080 u120 120),(R Z6542 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7479,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5023 u50 50) u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1485,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z1485,Z1485⟩,⟨(R u126 Z2394 126),Z6893,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,Z7704,Z3525,Z3525⟩⟩,⟨⟨Z629,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z629,Z629⟩,⟨(R u65 Z1703 65),Z6036,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z7073,Z2634,Z2634⟩,⟨Z3756,Z7801,Z3756,Z3756⟩⟩,⟨⟨Z788,(R Z5436 u91 91),Z788,Z788⟩,⟨(R u68 Z1863 68),Z6304,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2950 121),Z7262,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4927 u22 22) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6590,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,(R Z7568 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5052 u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1554,Z1554⟩,⟨(R (R Z2452 u107 107) u127 127),Z6925,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3614,(R Z7736 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z663,(R Z5347 u90 90),Z663,Z663⟩,⟨(R Z1760 u106 106),Z6118,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2664,Z7121,Z2664,Z2664⟩,⟨Z3854,Z7832,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,Z6348,Z1951,Z1951⟩,⟨Z3018,Z7295,Z3018,Z3018⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4405 u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z926 20),(R (R (R Z5504 u53 53) u91 91) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1993 7),Z6438,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3106,Z7418,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z303 7),Z4966,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1229 u84 84),(R Z5664 u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2268 u12 12),Z6656,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩,⟨⟨(R Z515 u12 12),(R Z5240 u22 22),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5797 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2501,(R Z6992 u28 28),Z2501,Z2501⟩,⟨Z3661,(R Z7760 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5385 u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6194 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7163,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4524 u38 38),Z35,Z35⟩,⟨(R Z1049 u53 53),(R Z5546 u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u56 Z2038 56),Z6500,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3203 126),Z7454,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5004 u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u28 28),(R Z5693 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z6708,Z2336,Z2336⟩,⟨Z3470,Z7686,Z3470,Z3470⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z5275 u22 22) u106 106),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨Z1658,(R Z5838 u50 50),Z1658,Z1658⟩,⟨Z2596,Z7048,Z2596,Z2596⟩,⟨Z3719,Z7781,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5422 u91 91) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u68 Z1848 68),Z6248,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7244,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R (R Z4195 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4635 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1125 u118 118),Z5593,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2089 57),(R Z6554 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z7486,Z3320,Z3320⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z5029,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1496,(R Z5733 u38 38),Z1496,Z1496⟩,⟨(R u63 Z2407 63),Z6897,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3569,Z7716,Z3569,Z3569⟩⟩,⟨⟨Z637,(R (R Z5313 u90 90) u91 91),Z637,Z637⟩,⟨(R Z1734 u38 38),Z6056,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2645,Z7079,Z2645,Z2645⟩,⟨Z3762,Z7812,Z3762,Z3762⟩⟩,⟨⟨(R u76 Z796 76),(R Z5441 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1893 u38 38),Z6318,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2954 121),Z7273,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4931 u22 22) u50 50),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1161 71),Z5627,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6602,Z2207,Z2207⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5208 u22 22) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u63 Z1563 63),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2461,Z6934,Z2461,Z2461⟩,⟨Z3618,(R Z7740 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z680,(R Z5358 u90 90),Z680,Z680⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,⟨(R u56 Z2672 56),(R Z7128 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3861,Z7844,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5473 u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1959,(R Z6364 u28 28),Z1959,Z1959⟩,⟨(R u57 Z3022 57),Z7302,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4348 u50 50) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4423,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5512 u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u71 Z2007 71),Z6452,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3118,Z7439,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4975 u53 53) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5668 u53 53) u106 106) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2288 76),Z6672,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3441,Z7632,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5248 u22 22) u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),Z1638,Z1638⟩,⟨Z2505,Z7004,Z2505,Z2505⟩,⟨Z3668,(R Z7764 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z719 7),(R Z5392 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z6208,Z1821,Z1821⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7171,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4555 u106 106) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R (R Z5553 u50 50) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2058,Z6518,Z2058,Z2058⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7459,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z334,(R (R Z5012 u106 106) u107 107),Z334,Z334⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5703 u53 53) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2345,Z6885,Z2345,Z2345⟩,⟨Z3500,(R Z7691 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z599,(R (R Z5286 u22 22) u50 50),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5845,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R Z7058 u28 28),Z2610,Z2610⟩,⟨Z3727,Z7791,Z3727,Z3727⟩⟩,⟨⟨Z758,(R Z5426 u91 91),Z758,Z758⟩,⟨(R u68 Z1853 68),Z6268,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7250 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,(R Z4204 u22 22)⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z4667,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1129,(R Z5601 u38 38),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6566 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z7522 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z369 71),Z5034,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2418 63),Z6901,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3575,Z7725,Z3575,Z3575⟩⟩,⟨⟨Z647,(R (R (R Z5321 u50 50) u90 90) u91 91),Z647,Z647⟩,⟨(R (R Z1738 u38 38) u50 50),Z6080,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨Z2649,Z7091,Z2649,Z2649⟩,⟨Z3786,Z7823,Z3786,Z3786⟩⟩,⟨⟨Z800,(R (R (R Z5450 u53 53) u91 91) u117 117),Z800,Z800⟩,⟨Z1898,Z6330,Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z7281,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4944 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u71 Z1169 71),Z5633,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,Z6620,Z2243,Z2243⟩,⟨Z3385,(R Z7593 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z436,(R (R (R Z5213 u22 22) u91 91) u107 107),Z436,Z436⟩,⟨Z1574,(R Z5772 u106 106),Z1574,Z1574⟩,⟨(R (R Z2477 u46 46) u64 64),Z6941,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3633,(R Z7745 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z686,(R (R Z5365 u38 38) u90 90),Z686,Z686⟩,⟨Z1773,Z6152,Z1773,Z1773⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7135 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3866,Z7848,Z3866,Z3866⟩⟩,⟨⟨Z859,(R Z5481 u91 91),Z859,Z859⟩,⟨(R Z1971 u118 118),Z6390,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3032 57),Z7342,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4356 u53 53) u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4383 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R (R Z5488 u50 50) u91 91),Z909,Z909⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨Z3071,Z7388,Z3071,Z3071⟩⟩,⟨⟨Z291,(R (R Z4956 u91 91) u106 106),Z291,Z291⟩,⟨Z1182,(R (R Z5648 u53 53) u117 117),Z1182,Z1182⟩,⟨Z2250,Z6638,Z2250,Z2250⟩,⟨Z3412,Z7602,Z3412,Z3412⟩⟩,⟨⟨Z460,(R (R Z5225 u22 22) u106 106),Z460,Z460⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5781 u106 106),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2484,Z6967,Z2484,Z2484⟩,⟨Z3644,(R Z7751 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z700,(R (R (R Z5373 u90 90) u106 106) u107 107),Z700,Z700⟩,⟨Z1790,Z6168,Z1790,Z1790⟩,⟨Z2706,Z7143,Z2706,Z2706⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R (R Z5517 u53 53) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2018 71),Z6476,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4985 u50 50),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6688,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3449,Z7671,Z3449,Z3449⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1650,(R Z5817 u50 50),Z1650,Z1650⟩,⟨(R u121 Z2535 121),Z7017,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3692,Z7769,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1830,Z6224,Z1830,Z1830⟩,⟨(R (R Z2877 u117 117) u127 127),Z7198,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4099 u50 50)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4591 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,Z5564,Z1105,Z1105⟩,⟨(R Z2077 u120 120),(R Z6534 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3302 126),Z7469,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5019 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5717 u38 38) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6890,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R Z7696 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z623,(R Z5293 u22 22),Z623,Z623⟩,⟨(R u65 Z1698 65),(R (R Z5864 u53 53) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,Z7066,Z2620,Z2620⟩,⟨Z3741,Z7796,Z3741,Z3741⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5433 u91 91) u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u68 Z1859 68),Z6292,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2947 57),(R Z7256 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4715 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5617 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6584,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3335,(R Z7529 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R (R Z5754 u106 106) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),Z6920,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3596,Z7732,Z3596,Z3596⟩⟩,⟨⟨Z653,(R Z5340 u90 90),Z653,Z653⟩,⟨Z1754,Z6108,Z1754,Z1754⟩,⟨Z2661,Z7113,Z2661,Z2661⟩,⟨Z3830,Z7829,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5458 u38 38) u50 50) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1921 u117 117),Z6340,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),Z7289,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4399 u50 50),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5494 u50 50) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6428,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7407,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4960 u50 50) u91 91),Z295,Z295⟩,⟨(R u56 Z1202 56),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2259,Z6646,Z2259,Z2259⟩,⟨Z3420,Z7615,Z3420,Z3420⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5236 u22 22) u38 38),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1606,(R (R (R Z5792 u53 53) u107 107) u117 117),Z1606,Z1606⟩,⟨Z2491,Z6987,Z2491,Z2491⟩,⟨Z3651,(R Z7757 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z704,(R (R Z5382 u90 90) u107 107),Z704,Z704⟩,⟨(R Z1814 u67 67),Z6184,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7153,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4515 u38 38) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5534 u38 38),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6492,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3199 126),(R Z7450 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4992 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5688,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2323,Z6698,Z2323,Z2323⟩,⟨Z3456,Z7681,Z3456,Z3456⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z5269 u22 22) u106 106),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1655,(R Z5826 u50 50),Z1655,Z1655⟩,⟨(R u121 Z2548 121),Z7037,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,Z7778,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),(R Z5419 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1844 u4 4),Z6236,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u56 Z2884 56),Z7222,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4615 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5577 u53 53) u117 117),Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R Z6548 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3317,Z7481,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),(R Z5024 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1487,Z1487⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3563,Z7708,Z3563,Z3563⟩⟩,⟨⟨Z631,(R (R Z5301 u22 22) u50 50),Z631,Z631⟩,⟨(R u65 Z1704 65),Z6040,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z7075,Z2635,Z2635⟩,⟨Z3757,Z7808,Z3757,Z3757⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5437 u50 50) u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u68 Z1864 68),Z6308,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2951 121),Z7263,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4236 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4928 u22 22) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5623 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6592,Z2194,Z2194⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5196 u22 22) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u63 Z1557 63),(R (R Z5759 u106 106) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6927,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3615,(R Z7737 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5348 u53 53) u90 90) u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1762 u106 106),Z6120,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z7123,Z2665,Z2665⟩,⟨Z3858,Z7836,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5467 u50 50) u91 91) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,Z6352,Z1954,Z1954⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7297 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4407 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5509,Z932,Z932⟩,⟨(R u7 Z1995 7),Z6440,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3114,Z7419,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z304 7),(R Z4968 u38 38),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5665 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2285,Z6662,Z2285,Z2285⟩,⟨Z3427,Z7629,Z3427,Z3427⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5241 u22 22) u50 50),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5798 u53 53) u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2502,(R Z6996 u28 28),Z2502,Z2502⟩,⟨Z3663,(R Z7761 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,⟨(R u56 Z2832 56),Z7164,(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4527 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R (R (R Z5547 u53 53) u106 106) u117 117),Z1051,Z1051⟩,⟨(R u56 Z2047 56),Z6502,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3205 126),Z7456,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5007 u38 38),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5694 u50 50) u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z6710,Z2339,Z2339⟩,⟨Z3471,(R Z7688 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1659,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1659,Z1659⟩,⟨Z2602,Z7049,Z2602,Z2602⟩,⟨Z3722,Z7787,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z749 71),(R Z5423 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1850,Z6252,Z1850,Z1850⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7246,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R Z4196 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4643,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5594 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2095 57),(R Z6558 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z7488,Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5030 u50 50),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1497,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1497,Z1497⟩,⟨(R u63 Z2409 63),Z6898,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3570,Z7717,Z3570,Z3570⟩⟩,⟨⟨Z641,(R (R Z5314 u90 90) u91 91),Z641,Z641⟩,⟨(R (R Z1735 u38 38) u50 50),Z6060,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2646,Z7080,Z2646,Z2646⟩,⟨Z3763,Z7813,Z3763,Z3763⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5444 u91 91) u106 106),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6320,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2955 121),Z7274,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4932 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1163 71),(R (R Z5628 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z6610,Z2210,Z2210⟩,⟨Z3380,(R Z7590 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5209 u22 22) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1566 63),(R Z5766 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2463,(R Z6936 u28 28),Z2463,Z2463⟩,⟨Z3619,(R Z7741 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z681,(R (R (R Z5359 u53 53) u90 90) u117 117),Z681,Z681⟩,⟨Z1766,(R Z6132 u28 28),Z1766,Z1766⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z7130 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3862,Z7845,Z3862,Z3862⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5474 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z6368,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7303,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4431 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5513,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2010 71),(R Z6456 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3119,Z7440,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z312 7),Z4979,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1239 57),(R Z5670 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6674,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3443,(R Z7633 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z5251 u22 22),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1639,(R (R Z5805 u50 50) u107 107),Z1639,Z1639⟩,⟨Z2506,Z7005,Z2506,Z2506⟩,⟨Z3670,(R Z7765 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5393 u53 53) u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z6212,Z1823,Z1823⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7172,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4559 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5555 u53 53) u107 107) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2061,Z6520,Z2061,Z2061⟩,⟨(R u63 Z3231 63),Z7461,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5014 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R (R (R Z5711 u38 38) u50 50) u106 106),Z1447,Z1447⟩,⟨Z2346,Z6886,Z2346,Z2346⟩,⟨Z3501,(R Z7692 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z5287 u22 22),Z609,Z609⟩,⟨(R u65 Z1689 65),(R (R Z5848 u53 53) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u118 118),Z7059,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3729,Z7792,Z3729,Z3729⟩⟩,⟨⟨Z774,(R (R (R Z5427 u53 53) u91 91) u117 117),Z774,Z774⟩,⟨(R u68 Z1854 68),Z6272,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2940 57),(R Z7252 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4205 u22 22)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z4679 u50 50) u53 53) u117 117),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5602 u38 38) u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6568 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7523 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R Z5036 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1535 126),(R (R Z5741 u38 38) u50 50),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2420 63),Z6910,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3589,Z7726,Z3589,Z3589⟩⟩,⟨⟨Z649,(R (R Z5322 u90 90) u91 91),Z649,Z649⟩,⟨Z1741,Z6084,Z1741,Z1741⟩,⟨Z2651,(R Z7097 u28 28),Z2651,Z2651⟩,⟨Z3787,Z7825,Z3787,Z3787⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5454 u38 38) u91 91) u106 106),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1899,Z6332,Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z7283,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨Z287,(R (R (R Z4948 u53 53) u90 90) u117 117),Z287,Z287⟩,⟨(R u71 Z1171 71),(R (R Z5634 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z6622,Z2244,Z2244⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R Z5214 u22 22) u91 91),Z440,Z440⟩,⟨Z1581,(R (R Z5774 u50 50) u106 106),Z1581,Z1581⟩,⟨(R (R Z2478 u46 46) u64 64),Z6942,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3635,(R Z7746 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z687,(R (R (R Z5367 u38 38) u50 50) u90 90),Z687,Z687⟩,⟨Z1779,Z6154,Z1779,Z1779⟩,⟨(R u20 Z2686 20),(R Z7136 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3868,Z7849,Z3868,Z3868⟩⟩,⟨⟨Z864,(R (R Z5482 u50 50) u91 91),Z864,Z864⟩,⟨(R Z1973 u118 118),Z6392,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3033 57),Z7349,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4364 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4387 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5489 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6412 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7396,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4957 u91 91) u107 107),Z292,Z292⟩,⟨(R u20 Z1187 20),(R (R Z5653 u38 38) u106 106),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2253,Z6640,Z2253,Z2253⟩,⟨Z3413,Z7603,Z3413,Z3413⟩⟩,⟨⟨(R Z462 u12 12),(R Z5227 u22 22),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1603 u127 127),(R (R (R Z5784 u53 53) u106 106) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2485,(R Z6982 u28 28),Z2485,Z2485⟩,⟨Z3645,(R Z7752 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z701,(R (R (R Z5376 u50 50) u90 90) u106 106),Z701,Z701⟩,⟨Z1791,Z6172,Z1791,Z1791⟩,⟨(R (R Z2714 u84 84) u120 120),Z7145,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4469 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),Z5519,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),Z6480,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7447 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5678 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6690,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,Z7672,Z3451,Z3451⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z5263 u22 22) u38 38),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1651,(R (R Z5819 u53 53) u117 117),Z1651,Z1651⟩,⟨(R u121 Z2541 121),Z7018,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z7771,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5406 u50 50) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1832,Z6226,Z1832,Z1832⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7200,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4100 u50 50)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4595 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z5566 u50 50),Z1108,Z1108⟩,⟨Z2078,(R Z6536 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3303 126),Z7470,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5021 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5718 u38 38) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2388 126),(R Z6891 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3521,Z7701,Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R (R Z5294 u22 22) u53 53) u117 117),Z625,Z625⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z7070,Z2623,Z2623⟩,⟨Z3752,Z7798,Z3752,Z3752⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5434 u91 91) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u68 Z1860 68),Z6296,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7258,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4716 u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5618 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2160 u58 58),Z6586,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3337,Z7537,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z402 1),(R Z5045 u50 50),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1547 u90 90),(R (R (R Z5755 u50 50) u106 106) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6922 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3609,(R Z7733 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z654,(R Z5344 u90 90),Z654,Z654⟩,⟨Z1757,Z6112,Z1757,Z1757⟩,⟨Z2662,Z7115,Z2662,Z2662⟩,⟨Z3835,Z7830,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5459 u38 38) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1922 u117 117),Z6342,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7292,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4400 u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R (R (R Z5495 u50 50) u53 53) u91 91) u117 117),Z917,Z917⟩,⟨(R u7 Z1990 7),Z6432,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3102,(R Z7413 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z296,(R Z4961 u91 91),Z296,Z296⟩,⟨Z1210,(R Z5661 u38 38),Z1210,Z1210⟩,⟨(R Z2264 u12 12),Z6648,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3422,Z7617,Z3422,Z3422⟩⟩,⟨⟨Z493,(R (R Z5238 u22 22) u107 107),Z493,Z493⟩,⟨Z1614,(R Z5794 u107 107),Z1614,Z1614⟩,⟨Z2495,Z6988,Z2495,Z2495⟩,⟨Z3654,(R Z7758 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z705,(R (R Z5383 u90 90) u107 107),Z705,Z705⟩,⟨(R (R Z1815 u67 67) u107 107),Z6188,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7154,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4519 u38 38) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z5538 u38 38) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2024,(R Z6494 u28 28),Z2024,Z2024⟩,⟨(R u126 Z3200 126),(R Z7451 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4997,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5689 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6700,Z2332,Z2332⟩,⟨Z3458,Z7683,Z3458,Z3458⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5272 u22 22) u106 106),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1656,(R (R Z5828 u53 53) u117 117),Z1656,Z1656⟩,⟨(R Z2556 u117 117),Z7039,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,Z7779,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5420 u38 38) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1846,Z6240,Z1846,Z1846⟩,⟨(R u56 Z2885 56),(R Z7238 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4623,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5582 u53 53) u117 117),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R Z6550 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3318,Z7482,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1490,(R Z5730 u38 38),Z1490,Z1490⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,⟨Z3564,Z7713,Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R (R Z5303 u22 22) u53 53) u117 117),Z632,Z632⟩,⟨Z1706,Z6044,Z1706,Z1706⟩,⟨Z2638,Z7077,Z2638,Z2638⟩,⟨Z3759,Z7809,Z3759,Z3759⟩⟩,⟨⟨(R u76 Z791 76),(R Z5438 u91 91),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1865,(R Z6310 u28 28),Z1865,Z1865⟩,⟨(R u121 Z2952 121),Z7265,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4929 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z5625,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6596,Z2196,Z2196⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,(R (R Z5762 u50 50) u106 106),Z1558,Z1558⟩,⟨Z2454,Z6928,Z2454,Z2454⟩,⟨Z3616,(R Z7738 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5352 u38 38) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1763 u106 106),Z6124,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z7124,Z2666,Z2666⟩,⟨Z3859,Z7839,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5468 u91 91) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1955,Z6356,Z1955,Z1955⟩,⟨(R u57 Z3020 57),Z7298,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4339 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4408 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z5510 u38 38),Z943,Z943⟩,⟨(R u7 Z1996 7),Z6444,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3115,(R Z7434 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z305 7),Z4971,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5666 u50 50) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2286 76),Z6664,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3428,Z7630,Z3428,Z3428⟩⟩,⟨⟨Z519,(R Z5242 u22 22),Z519,Z519⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5800 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2503,(R Z6999 u28 28),Z2503,Z2503⟩,⟨Z3665,(R Z7762 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z714 7),(R Z5390 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z6202,Z1819,Z1819⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7165,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5551 u107 107),Z1054,Z1054⟩,⟨(R Z2052 u38 38),Z6512,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3206 126),Z7457,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R Z5696 u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2342,Z6712,Z2342,Z2342⟩,⟨Z3472,(R Z7689 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5280 u22 22) u107 107),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u1 Z1663 1),(R Z5841 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),Z7055,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3725,Z7788,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z751 71),(R Z5424 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u68 Z1851 68),(R Z6256 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7247,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4651 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5598 u38 38) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u57 Z2100 57),(R Z6560 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z5031,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1498,(R Z5736 u38 38),Z1498,Z1498⟩,⟨(R u63 Z2413 63),Z6899,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,Z7722,Z3572,Z3572⟩⟩,⟨⟨Z644,(R (R (R Z5317 u90 90) u91 91) u106 106),Z644,Z644⟩,⟨(R Z1736 u50 50),(R Z6062 u28 28),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2647,Z7088,Z2647,Z2647⟩,⟨Z3764,Z7816,Z3764,Z3764⟩⟩,⟨⟨Z798,(R Z5447 u91 91),Z798,Z798⟩,⟨(R (R Z1895 u38 38) u53 53),Z6324,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2956 121),Z7276,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4933 u22 22) u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6614,Z2212,Z2212⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5210 u22 22) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1571 63),(R (R Z5768 u50 50) u106 106),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2472,Z6937,Z2472,Z2472⟩,⟨Z3620,(R Z7742 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z682,(R Z5361 u90 90),Z682,Z682⟩,⟨Z1767,Z6136,Z1767,Z1767⟩,⟨(R u56 Z2683 56),(R Z7132 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3863,Z7846,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5475 u50 50) u91 91) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1965,Z6380,Z1965,Z1965⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7305,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R (R Z4353 u53 53) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5514,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u71 Z2012 71),Z6460,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3120,Z7443,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z315 7),(R Z4981 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),(R Z5672 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6678,Z2295,Z2295⟩,⟨Z3445,(R Z7643 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z5253 u22 22),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1640,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1640,Z1640⟩,⟨Z2507,Z7008,Z2507,Z2507⟩,⟨Z3689,(R Z7766 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R Z5395 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,Z6216,Z1824,Z1824⟩,⟨(R (R Z2874 u117 117) u120 120),Z7173,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z4091⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u117 117),Z5559,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2067,Z6524,Z2067,Z2067⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7463,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5015 u50 50) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R (R Z5712 u38 38) u106 106),Z1461,Z1461⟩,⟨Z2347,Z6887,Z2347,Z2347⟩,⟨Z3503,(R Z7693 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z615,(R (R (R Z5288 u22 22) u53 53) u117 117),Z615,Z615⟩,⟨(R u65 Z1692 65),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u118 118),Z7061,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3733,Z7793,Z3733,Z3733⟩⟩,⟨⟨(R Z779 u12 12),(R Z5429 u91 91),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1855,Z6276,Z1855,Z1855⟩,⟨(R u57 Z2941 57),(R Z7253 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4680 u50 50) u53 53) u117 117),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z5603 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6572,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3328,(R Z7524 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨(R u126 Z1536 126),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2423,Z6912,Z2423,Z2423⟩,⟨Z3591,Z7727,Z3591,Z3591⟩⟩,⟨⟨Z650,(R (R (R (R Z5323 u53 53) u90 90) u91 91) u117 117),Z650,Z650⟩,⟨Z1744,Z6086,Z1744,Z1744⟩,⟨Z2656,Z7100,Z2656,Z2656⟩,⟨Z3789,Z7826,Z3789,Z3789⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5455 u38 38) u91 91) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1902,Z6334,Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z7285,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z288,(R Z4952 u91 91),Z288,Z288⟩,⟨(R u71 Z1172 71),(R Z5638 u50 50),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z6628,Z2245,Z2245⟩,⟨Z3388,(R Z7595 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z446,(R (R (R Z5216 u22 22) u50 50) u91 91),Z446,Z446⟩,⟨Z1582,(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),Z1582,Z1582⟩,⟨(R (R Z2480 u46 46) u64 64),Z6944,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3637,(R Z7747 u28 28),Z3637,Z3637⟩⟩,⟨⟨Z689,(R (R Z5368 u38 38) u90 90),Z689,Z689⟩,⟨Z1787,Z6160,Z1787,Z1787⟩,⟨Z2694,Z7138,Z2694,Z2694⟩,⟨Z3875,Z7851,Z3875,Z3875⟩⟩,⟨⟨(R u20 Z866 20),(R Z5483 u91 91),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1974 u118 118),Z6400,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3034 57),(R Z7354 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4391,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5490 u53 53) u91 91) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7404,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z293,(R Z4958 u91 91),Z293,Z293⟩,⟨(R u56 Z1191 56),(R Z5656 u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2254,Z6642,Z2254,Z2254⟩,⟨Z3415,Z7604,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5789 u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2488,Z6983,Z2488,Z2488⟩,⟨Z3647,(R Z7753 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z702,(R (R Z5377 u90 90) u106 106),Z702,Z702⟩,⟨Z1797,Z6176,Z1797,Z1797⟩,⟨(R (R Z2715 u84 84) u120 120),Z7147,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4483,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z983 20),Z5527,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u71 Z2021 71),Z6484,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3195 126),(R Z7448 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4987 u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5680,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6692,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3452,Z7678,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1653,Z5821,Z1653,Z1653⟩,⟨(R u121 Z2542 121),Z7027,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7772,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1835,Z6228,Z1835,Z1835⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7217 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R (R Z5568 u53 53) u117 117),Z1110,Z1110⟩,⟨(R Z2079 u120 120),(R Z6538 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3306 126),Z7472,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z360 u4 4),(R Z5022 u107 107),(R Z360 u4 4),(R Z360 u4 4)⟩,⟨Z1476,(R (R (R Z5719 u38 38) u50 50) u107 107),Z1476,Z1476⟩,⟨(R u126 Z2390 126),Z6892,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7703,Z3524,Z3524⟩⟩,⟨⟨Z628,(R (R Z5298 u22 22) u50 50),Z628,Z628⟩,⟨(R u65 Z1701 65),Z6032,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z7072 u28 28),Z2632,Z2632⟩,⟨Z3754,Z7799,Z3754,Z3754⟩⟩,⟨⟨(R u76 Z785 76),(R Z5435 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u68 Z1862 68),Z6300,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2949 121),Z7261,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4922 u22 22) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5619 u50 50) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6588,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3341,Z7561,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5047 u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,(R (R Z5756 u106 106) u107 107),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6923,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3613,(R Z7734 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z657,(R (R Z5346 u50 50) u90 90),Z657,Z657⟩,⟨(R Z1759 u106 106),Z6114,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2663,Z7116,Z2663,Z2663⟩,⟨Z3837,Z7831,Z3837,Z3837⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5460 u38 38) u53 53) u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1923 u117 117),Z6344,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7294,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4404,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z919 20),(R (R (R Z5499 u53 53) u91 91) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1992 7),Z6434,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3104,Z7416,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4962 u53 53) u91 91) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R (R Z5663 u106 106) u107 107),Z1222,Z1222⟩,⟨(R Z2267 u12 12),Z6652,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3424,Z7623,Z3424,Z3424⟩⟩,⟨⟨(R Z514 u12 12),(R Z5239 u22 22),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5796 u50 50) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2497,Z6991,Z2497,Z2497⟩,⟨Z3656,(R Z7759 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6192,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2825,Z7158,Z2825,Z2825⟩,(R Z4063 u91 91)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4523 u38 38),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5545 u50 50) u106 106),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2030,(R Z6496 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3202 126),(R Z7452 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4998 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z5691,Z1358,Z1358⟩,⟨Z2334,Z6702,Z2334,Z2334⟩,⟨Z3469,Z7684,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1657,(R (R Z5833 u53 53) u117 117),Z1657,Z1657⟩,⟨Z2589,Z7046,Z2589,Z2589⟩,⟨Z3715,Z7780,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5421 u91 91) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1847,Z6244,Z1847,Z1847⟩,⟨(R u56 Z2888 56),Z7243,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4624,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u118 118),(R Z5588 u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2086 57),(R Z6552 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7484,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z364 71),(R Z5027 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1495,(R (R Z5732 u38 38) u50 50),Z1495,Z1495⟩,⟨(R u63 Z2404 63),Z6896,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3566,Z7714,Z3566,Z3566⟩⟩,⟨⟨Z635,(R (R (R Z5308 u22 22) u53 53) u117 117),Z635,Z635⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨Z2644,Z7078,Z2644,Z2644⟩,⟨Z3760,Z7810,Z3760,Z3760⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5439 u53 53) u91 91) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1871,Z6316,Z1871,Z1871⟩,⟨(R u121 Z2953 121),Z7267,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨Z247,(R Z4930 u22 22),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5626 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6600,Z2198,Z2198⟩,⟨Z3376,(R Z7588 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5206 u22 22) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1560 63),(R Z5763 u106 106),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,Z6930,Z2459,Z2459⟩,⟨Z3617,(R Z7739 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z679,(R Z5355 u90 90),Z679,Z679⟩,⟨(R Z1764 u106 106),Z6126,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2671 56),Z7126,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3860,Z7843,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z6362 u28 28),Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4416,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5511 u106 106),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u7 Z1997 7),Z6448,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,Z7437,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z306 7),(R Z4973 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5667 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2287 76),Z6668,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3430,Z7631,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z5243 u22 22) u53 53) u117 117),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1637,(R (R Z5802 u50 50) u107 107),Z1637,Z1637⟩,⟨Z2504,Z7002,Z2504,Z2504⟩,⟨Z3666,(R Z7763 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5391 u50 50) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,Z6206,Z1820,Z1820⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7166,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4547 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,(R Z5552 u107 107),Z1060,Z1060⟩,⟨Z2057,Z6516,Z2057,Z2057⟩,⟨(R u126 Z3209 126),Z7458,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5010 u38 38),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u76 Z1439 76),(R (R Z5698 u53 53) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2344,Z6884,Z2344,Z2344⟩,⟨Z3475,(R Z7690 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5283 u22 22) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u1 Z1666 1),(R (R Z5843 u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),Z7056,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3726,Z7789,Z3726,Z3726⟩⟩,⟨⟨Z754,(R (R Z5425 u50 50) u91 91),Z754,Z754⟩,⟨Z1852,Z6260,Z1852,Z1852⟩,⟨(R u56 Z2897 56),(R Z7248 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4659 u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5599 u38 38) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2102 57),(R Z6562 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3323,(R Z7512 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5032 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1499,(R (R Z5738 u38 38) u50 50),Z1499,Z1499⟩,⟨(R u63 Z2415 63),Z6900,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3574,Z7723,Z3574,Z3574⟩⟩,⟨⟨Z646,(R (R Z5319 u90 90) u91 91),Z646,Z646⟩,⟨(R (R Z1737 u38 38) u50 50),Z6068,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2648,Z7090,Z2648,Z2648⟩,⟨Z3784,Z7822,Z3784,Z3784⟩⟩,⟨⟨Z799,(R Z5449 u91 91),Z799,Z799⟩,⟨(R Z1897 u53 53),Z6328,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2957 121),Z7277,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z4935 u22 22),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u71 Z1167 71),(R Z5632 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z6618,Z2242,Z2242⟩,⟨Z3384,(R Z7592 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5212 u22 22) u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1572 63),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6939,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3632,(R Z7743 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z683,(R (R (R Z5364 u38 38) u90 90) u107 107),Z683,Z683⟩,⟨Z1770,Z6142,Z1770,Z1770⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7134 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3864,Z7847,Z3864,Z3864⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,Z6386,Z1968,Z1968⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R (R Z4355 u53 53) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5515 u50 50),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u71 Z2013 71),Z6468,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3121,(R Z7444 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z316 7),Z4983,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1245 57),(R Z5673 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6680,Z2310,Z2310⟩,⟨Z3446,(R Z7649 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1643,(R Z5809 u107 107),Z1643,Z1643⟩,⟨(R u57 Z2521 57),Z7011,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3690,(R Z7767 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5399 u53 53) u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z6218,Z1826,Z1826⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7178 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4092⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4583 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1075 u117 117),Z5561,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2071,Z6526,Z2071,Z2071⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7464,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5016 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6888,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7694 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z620,(R Z5290 u22 22),Z620,Z620⟩,⟨(R u65 Z1694 65),(R Z5855 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7063,Z2613,Z2613⟩,⟨Z3735,Z7794,Z3735,Z3735⟩⟩,⟨⟨(R Z780 u12 12),(R Z5431 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u68 Z1857 68),Z6284,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2945 57),(R Z7254 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4695 u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6576,Z2151,Z2151⟩,⟨Z3331,(R Z7526 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5038 u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z6913,Z2429,Z2429⟩,⟨Z3593,Z7728,Z3593,Z3593⟩⟩,⟨⟨Z651,(R Z5332 u90 90),Z651,Z651⟩,⟨Z1750,Z6092,Z1750,Z1750⟩,⟨Z2658,Z7102,Z2658,Z2658⟩,⟨Z3823,Z7827,Z3823,Z3823⟩⟩,⟨⟨Z808,(R (R Z5456 u38 38) u91 91),Z808,Z808⟩,⟨Z1919,Z6336,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7286,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z289,(R Z4953 u91 91),Z289,Z289⟩,⟨(R u71 Z1174 71),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2247,Z6632,Z2247,Z2247⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z450,(R (R (R (R Z5218 u22 22) u53 53) u91 91) u117 117),Z450,Z450⟩,⟨(R Z1600 u91 91),(R (R Z5777 u50 50) u106 106),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2481,(R Z6961 u28 28),Z2481,Z2481⟩,⟨Z3641,(R Z7749 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z695,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),Z695,Z695⟩,⟨Z1788,Z6162,Z1788,Z1788⟩,⟨Z2695,Z7140,Z2695,Z2695⟩,⟨Z3880,Z7852,Z3880,Z3880⟩⟩,⟨⟨(R u20 Z878 20),(R (R (R Z5484 u53 53) u91 91) u117 117),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1975 u118 118),Z6404,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3046 121),(R Z7359 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4375⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31282 ok31282)
