import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s39155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 1044928582104989718) (lf 57349)) (node (lf 2886000675) (lf 8043618171436002656284) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8265006138411358617658) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 134702523777060) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81000834017453136398098442) (lf 3441023) (lf 828755800930730020) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 819749698637578284) (lf 26941055131685) (lf 26941055131685)) (node (lf 58829979607107) (lf 8486484164185122619456) (lf 58829979607107) (lf 58829979607107)) (node (lf 110621361574202983892762670) (lf 1103512763341062206) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 105561572507655) (lf 891813893100847152) (lf 14161240211)) (node (lf 1466419) (lf 100061329932340) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 14630600794) (lf 6510223433) (lf 6510223433)) (node (lf 9445854496202495295672) (lf 7969687071156861091852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1946329101) (lf 100064014286872) (lf 8781623067663315697738) (lf 1946329101)) (node (lf 12685107373) (lf 8456585268) (lf 12685107373) (lf 12685107373)) (node (lf 794715) (lf 1130525561656688652) (lf 794715) (lf 794715)) (node (lf 3326235) (lf 7305604288900155785236) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1204363) (lf 3391835) (lf 7305766419586253045782) (lf 1204363)) (node (lf 29140078338083) (lf 900805695837372444) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907571875973) (lf 918836587021303866) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 1130512369261789222) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385041) (lf 85769020735499) (lf 972878685588357156) (lf 385041)) (node (lf 97318390243469) (lf 8486367059599694495788) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 918844283602698312) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 1130525566220091472) (lf 2023669) (lf 2023669))) (node (node (lf 84022336846697872777953286) (lf 15033524320) (lf 936853188446388286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 981890277923356724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 1032298) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 7010510422517748121612) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 15435874328) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 8043645207327418089526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658228184424395685918) (lf 134705744871444) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1351813) (lf 3424615) (lf 7453250302382673575962) (lf 1351813)) (node (lf 6912663591) (lf 981870487788011548) (lf 6912663591) (lf 6912663591)) (node (lf 1035941177416278210) (lf 1008908578226700346) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266394278) (lf 1130525563669954602) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695903) (lf 102263909990452) (lf 882806693175001126) (lf 1695903)) (node (lf 7449468967) (lf 123156845821996) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697860) (lf 13690912844) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2040053) (lf 5903624713299868942348) (lf 2040053) (lf 2040053))) (node (node (lf 1261056276323049492) (lf 123152416636939) (lf 1071967774337515594) (lf 1261056276323049492)) (node (lf 135801968320663) (lf 981896874993221684) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 8486529214475047567450) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 855785093665898508) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 8456585240) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 119858981978166) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 138004279771158) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 972878684514615316) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1638544) (lf 3391859) (lf 7305703374689027883040) (lf 1638544)) (node (lf 1400875) (lf 918828887084269612) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 8043699256020504772672) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630363545429098538) (lf 138002266783818) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1712273) (lf 102260353220619) (lf 1071984265803972646) (lf 1712273)) (node (lf 4362477615) (lf 9150566939844758159404) (lf 4362477615) (lf 4362477615)) (node (lf 14027448523) (lf 1026932872340865100) (lf 14027448523) (lf 14027448523)) (node (lf 136356019617974) (lf 6272568601973985820684) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 120409073868947) (lf 1026915279751708696) (lf 1044943977952362558) (lf 120409073868947)) (node (lf 34638576050203) (lf 7114244148) (lf 34638576050203) (lf 34638576050203)) (node (lf 16644776136) (lf 1117019159881777254) (lf 16644776136) (lf 16644776136)) (node (lf 3195157) (lf 7674755338759085572108) (lf 3195157) (lf 3195157))) (node (node (lf 106113677910173) (lf 85767678754844) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 8486484158687564480566) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564843680) (lf 1130534358689366042) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522881) (lf 8781623037976501747732) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 7305703369191469744150) (lf 155655)) (node (lf 11208532131) (lf 837755301054070812) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 1130512369127571492) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112711552868493) (lf 85763786211335) (lf 1044928583044513828) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 102266124582956) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113813212455107) (lf 8412724209487914467392) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 1130534361507938372) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83417800140907063963435012) (lf 13422362635) (lf 1071957878195994672) (lf 83417800140907063963435012)) (node (lf 12550856883) (lf 100062672109620) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 126458870415456) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056429) (lf 6493974566855176880140) (lf 2056429) (lf 2056429))) (node (node (lf 103914654638235) (lf 12885426200) (lf 1044957173836922968) (lf 103914654638235)) (node (lf 12684992669) (lf 837769592020877366) (lf 12684992669) (lf 12684992669)) (node (lf 794653) (lf 1103472078591655956) (lf 794653) (lf 794653)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3211615) (lf 1044943975268007958) (lf 1597587)) (node (lf 55528894341157) (lf 10469687324) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 125356808634426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726957799) (lf 1130525563401519142) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647179) (lf 918828887084204043) (lf 7231979450987862016036) (lf 647179)) (node (lf 8707709976289488486540) (lf 7527172396562072010796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448837) (lf 125357748158536) (lf 5436448837) (lf 5436448837)) (node (lf 2007219) (lf 1130525566756962392) (lf 2007219) (lf 2007219))) (node (node (lf 84023517546408279781031942) (lf 15435874315) (lf 891820490707484740) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 105560230330420) (lf 101717107957927) (lf 101717107957927)) (node (lf 119860928987282) (lf 1117012562409111638) (lf 119860928987282) (lf 119860928987282)) (node (lf 17248821441) (lf 7231889365801174908940) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 125351037157400) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405471) (lf 864791191127326774) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269373646) (lf 1130488178931875862) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375405) (lf 7674593213570546450452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 972878684917268506) (lf 13221601413)) (node (lf 127005875298467) (lf 1008892086894460956) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 1026922978078392378) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2214731789) (lf 425995) (lf 972878685722574886) (lf 2214731789)) (node (lf 12819243183) (lf 136350985551916) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027648652) (lf 126457528238156) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 6493920523659648335884) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 8456585227) (lf 1071971072872398928) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 704564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882073) (lf 1035947769519194202) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 972878683977744396) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 7379472334386467536924) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 12214681654) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287299617) (lf 1130494776270176282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473723) (lf 7231979442191768993812) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3408249) (lf 855785095008075808) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1008900880973856812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399365) (lf 119859653066816) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 138003608961118) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 102261695397899) (lf 7969786166841337839658) (lf 1204243)) (node (lf 4362477585) (lf 1026915280154820652) (lf 4362477585) (lf 4362477585)) (node (lf 13893198023) (lf 112158642618444) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 7453160222693544607756) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043618171440365453450) (lf 102258474123288) (lf 1044953873557159998) (lf 8043618171440365453450)) (node (lf 1414162721943142426) (lf 1035947767908483124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087579) (lf 1130485979237498892) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 8781559983183671934988) (lf 3211543) (lf 3211543))) (node (node (lf 123705863938193) (lf 85770363109404) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 1026920777712959542) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181475939) (lf 1130500274231050272) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 1044919786011836438) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 855785094336987158) (lf 286739)) (node (lf 11476983971) (lf 8043645193033766928412) (lf 11476983971) (lf 11476983971)) (node (lf 11953832472922519257092) (lf 8265042167208377647162) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229124) (lf 1130525563267301412) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 112711552966797) (lf 7113736203) (lf 7674638258362913259556) (lf 112711552966797)) (node (lf 97318390292645) (lf 837764097147093036) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 1026926275271098432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963120) (lf 134705745281094) (lf 24696963120) (lf 24696963120))) (node (node (lf 85771907383428) (lf 1026932871938015239) (lf 1044943977012838448) (lf 85771907383428)) (node (lf 12550824083) (lf 12482723892) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 126459138850916) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 1044923083875680268) (lf 2105533) (lf 2105533))) (node (node (lf 103914654638221) (lf 13422362648) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356211759) (lf 8486340043499488362550) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 1103478675661520916) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 6125057704176870785044) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1071984264730230806) (lf 1409392645)) (node (lf 125355869642914) (lf 126454307012636) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630687899719) (lf 981886979388653626) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608413863) (lf 138001058709546) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 981879286095626284) (lf 1044939578160955428) (lf 1187979)) (node (lf 3288719403) (lf 900814490588217388) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082885) (lf 13422805064) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 1130534362850115672) (lf 2023603) (lf 2023603))) (node (node (lf 12215050386) (lf 16644137080) (lf 127556503666756) (lf 12215050386)) (node (lf 135802505339063) (lf 109956934729780) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641470535) (lf 125351439925334) (lf 52232641470535) (lf 52232641470535)) (node (lf 3219847) (lf 7969759128750899150860) (lf 3219847) (lf 3219847))) (node (node (lf 6375858207) (lf 1035947767908483096) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 109963377180726) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269275294) (lf 1130496975025029142) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522861) (lf 828759098391920660) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3309935) (lf 8781623041275036631066) (lf 188423)) (node (lf 126456052375714) (lf 1035913684658733084) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852101) (lf 102263037968442) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835899593) (lf 1103500667773452336) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 837769595577647158) (lf 7231979452087373643814) (lf 5436088337)) (node (lf 16040452267) (lf 1026915279752052780) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 1026932871938097228) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 7305577262904345001996) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421711769747) (lf 1035913683047514136) (lf 1071978769453793374) (lf 87421711769747)) (node (lf 12886417590) (lf 15435874356) (lf 12886417590) (lf 12886417590)) (node (lf 66526426767385) (lf 1035951068054077536) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326221) (lf 7969849200743446724620) (lf 3326221) (lf 3326221))) (node (node (lf 53328528777233) (lf 8043555121041219354652) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691323553) (lf 1008906378532274230) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 1130507970409906202) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 1044939577087213588) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1269899) (lf 3506553) (lf 999900283084193824) (lf 1269899)) (node (lf 102815948431523) (lf 94566456131628) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107668971721) (lf 12885770304) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960551) (lf 1130511271360757822) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 12885426183) (lf 127555698245674) (lf 10134659219)) (node (lf 106114751783085) (lf 1035922480751755308) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 15301640278) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 6125012663782550487052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888236557) (lf 123151745187864) (lf 1044953873959813188) (lf 18143888236557)) (node (lf 105015911211163) (lf 1026943867054456884) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765570287405265141786) (lf 1130494775330652172) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 8781650055176219508748) (lf 3326231) (lf 3326231))) (node (node (lf 1008894837821505680) (lf 100066027552796) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 1116992771199942710) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130514567882424352) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 828752501456273430) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 972878684648833046) (lf 1138821)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 8043699252721969889338) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041038983332) (lf 1130500274633703462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980976582794) (lf 900805692213133319) (lf 855785095276511268) (lf 7527046286980976582794)) (node (lf 95119232770189) (lf 864785692227010604) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 1116998269160849472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1130522267282505802) (lf 974899) (lf 974899))) (node (node (lf 10470203524) (lf 704519) (lf 8781623053369664536624) (lf 10470203524)) (node (lf 1387137825643986964) (lf 1116994970222805044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 941365585509941392) (lf 15435907174) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058959936815292) (lf 7453223273088327909388) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 846763051944411276) (lf 704536) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823216705591) (lf 7379562420672666271798) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 1130514567077117972) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408169) (lf 7010501419716539875348) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 7969714100451206758426) (lf 4630683653)) (node (lf 125355869642884) (lf 1026906483659030556) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217821735768159698950) (lf 8486484160886587736122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 1130514568553513002) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1044953871812329508) (lf 1302667)) (node (lf 3154468903) (lf 8043699245025388494892) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1035937873914544200) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 134706148212846) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346069) (lf 125351037157387) (lf 127556637884486) (lf 48929945346069)) (node (lf 105015642841239) (lf 1117002666804314164) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151126) (lf 8456585302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 7305703363693911605260) (lf 3285391) (lf 3285391))) (node (node (lf 14966595743) (lf 1035951066443415576) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299262110) (lf 8486421108292781178934) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338129) (lf 1130514567211335702) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 855785094202769428) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1179780) (lf 3457393) (lf 1044926383752790048) (lf 1179780)) (node (lf 162730942447652) (lf 819749693805723692) (lf 162730942447652) (lf 162730942447652)) (node (lf 13490512069) (lf 8265042170506912530496) (lf 13490512069) (lf 13490512069)) (node (lf 136355080093896) (lf 138001461477438) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456909) (lf 864793387331960843) (lf 1044939578295173158) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 94566456410156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 981896876067078220) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407060603027) (lf 900814488306286616) (lf 7969876249829001691198) (lf 120407060603027)) (node (lf 136352328261814) (lf 119852807929908) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930377) (lf 1035953265735155812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 7674737324360576057356) (lf 3260687) (lf 3260687))) (node (node (lf 87045020344130017658339344) (lf 9150359765465805717532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557171361) (lf 1116992771199778870) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 1130517866014703642) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375425) (lf 1044943975133790228) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 1044949473497317408) (lf 42334217805837)) (node (lf 837765199746654346) (lf 8043600165833586163756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262142083443769540) (lf 1008911876090413120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735087) (lf 1130522266477199422) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 981890277923356679) (lf 7969903260431649685546) (lf 10403111059)) (node (lf 97318457409680) (lf 837769590141796404) (lf 97318457409680) (lf 97318457409680)) (node (lf 44535523156041) (lf 1032278) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445854497302812360920) (lf 7010456379322219577356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1946378253) (lf 12214255640) (lf 8781623065464292442182) (lf 1946378253)) (node (lf 9224227824150619963546) (lf 1035953265466703924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331868874) (lf 138001058463756) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195163) (lf 828744804740546580) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453062800) (lf 819740902544556060) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 7527136375461634375738) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 138004279853088) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 8781388851895389683734) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 828759098526138390) (lf 155653)) (node (lf 3422871587) (lf 8412553052910864777244) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 8412580091001303466042) (lf 14161600707) (lf 14161600707)) (node (lf 195719848296484) (lf 1130507971080994852) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 7231889378995314442276) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 7084387488397454164012) (lf 26941055131661) (lf 26941055131661)) (node (lf 99739700883462732043010058) (lf 981890278997311552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 1130534361105285182) (lf 16040902862) (lf 16040902862))) (node (node (lf 7748434236364146507923) (lf 105561572507659) (lf 936849889374634032) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 981884780365135924) (lf 3691421747) (lf 3691421747)) (node (lf 5436416017) (lf 136354072559706) (lf 5436416017) (lf 5436416017)) (node (lf 2056411) (lf 8191048000041778364428) (lf 2056411) (lf 2056411))) (node (node (lf 10477894764999764770828) (lf 12482723864) (lf 1044953874765119568) (lf 10477894764999764770828)) (node (lf 12685107357) (lf 7379535399074901999670) (lf 12685107357) (lf 12685107357)) (node (lf 745549) (lf 1130534357749841932) (lf 745549) (lf 745549)) (node (lf 3522845) (lf 7969687075554907602964) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3178845) (lf 7674701301061115166742) (lf 1335435)) (node (lf 3557138469) (lf 112160655638556) (lf 3557138469) (lf 3557138469)) (node (lf 125907840311429) (lf 12482953274) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012120989734) (lf 1130514568285077542) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 647185) (lf 85770362912779) (lf 999900283352629284) (lf 647185)) (node (lf 6936768500368374268044) (lf 864785693569187884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167996997) (lf 13422477384) (lf 5167996997) (lf 5167996997)) (node (lf 2056437) (lf 134705745363024) (lf 2056437) (lf 2056437))) (node (node (lf 84023517438318590189256710) (lf 15301640199) (lf 972881985465417790) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 1008911876090232884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107619411) (lf 16644030584) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884026638398) (lf 7453232280287582666764) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 4228128799) (lf 868376) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608856825886) (lf 8265006136212335362102) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658223678075989245982) (lf 138004279754772) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260715) (lf 828753600833699860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1613957) (lf 3457383) (lf 1044928582373425178) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 981870489130188828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457260597442) (lf 9150593969139103825978) (lf 126457260597442) (lf 126457260597442)) (node (lf 8781695141208057757862) (lf 1130534359763107882) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695919) (lf 105557411659787) (lf 891813892429758502) (lf 1695919)) (node (lf 7449600047) (lf 125355869110316) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 119860458373196) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007269) (lf 6051198665889813790732) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 123153758814219) (lf 972891881070067792) (lf 1269787)) (node (lf 7010591510958326464662) (lf 1026932871938015284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 1026940568922259546) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 882806691430170636) (lf 3514795) (lf 3514795))) (node (node (lf 14966579351) (lf 774704901304713244) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 123157516910646) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510288977) (lf 1130534358420930582) (lf 6510288977) (lf 6510288977)) (node (lf 3359035) (lf 999900282278887444) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13422952580) (lf 3424627) (lf 7674638256163890004000) (lf 13422952580)) (node (lf 58826892337187) (lf 11543150636) (lf 58826892337187) (lf 58826892337187)) (node (lf 14564270279) (lf 8265060184905422045248) (lf 14564270279) (lf 14564270279)) (node (lf 1630363545428901930) (lf 134704134553680) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879587985) (lf 981886982677020730) (lf 828759099868315690) (lf 11879587985)) (node (lf 4362477613) (lf 8412724198492798189612) (lf 4362477613) (lf 4362477613)) (node (lf 14027448519) (lf 1035940071595622476) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 1035922479140667416) (lf 7969930293024530235454) (lf 6862900449933387776138)) (node (lf 1414164371814629418) (lf 8456421428) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136354476007624) (lf 136347898544234) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227925) (lf 7969903243938975268876) (lf 3227925) (lf 3227925))) (node (node (lf 123705863954589) (lf 981870486713958428) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 981884781439172662) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214162190496) (lf 1130493677161185312) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3547567) (lf 1044957169273520148) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 7674638250666331865110) (lf 155659)) (node (lf 11476967587) (lf 7379562406379015110684) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 864793391492759610) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1130514568150859812) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95118293049477) (lf 85763786211339) (lf 828759099465662500) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 8043618180232095678508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 8486511185782886891584) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 1130514570432561222) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10182728842672787832836) (lf 981894675969933323) (lf 7969849220534656024624) (lf 10182728842672787832836)) (node (lf 12282388643) (lf 100064014286900) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 15033253984) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056381) (lf 828750301761896460) (lf 2056381) (lf 2056381))) (node (node (lf 86322065875085) (lf 1026926274868150296) (lf 1071984269159415896) (lf 86322065875085)) (node (lf 1564735) (lf 8043618185729653817398) (lf 1564735) (lf 1564735)) (node (lf 630813) (lf 1130493676355878932) (lf 630813) (lf 630813)) (node (lf 3277089) (lf 7305631310497920057364) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3244383) (lf 1044946174291296278) (lf 1597603)) (node (lf 125905692565667) (lf 119857237147676) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 12483117114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 138004279902246) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385031) (lf 11543085063) (lf 7305766427282834440228) (lf 385031)) (node (lf 8707709974640019669132) (lf 109962706092076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 126457259802696) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 134705745428568) (lf 2056439) (lf 2056439))) (node (node (lf 100615985488019) (lf 868359) (lf 909834889216999492) (lf 100615985488019)) (node (lf 101717107957911) (lf 1116998268757737524) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 1026943867054456918) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303889002688) (lf 7305676342096147333132) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375596059) (lf 126450683002904) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 1130491477466808342) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 7969741118750436147220) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 1044939577489866778) (lf 11074183301)) (node (lf 127005875364007) (lf 1026906484061798428) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1035930175990972474) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 1130512369932877872) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 1138740) (lf 999900283486847014) (lf 3288473613)) (node (lf 16040468655) (lf 11543756844) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 13691076684) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 828743704692031500) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590831888008332066826) (lf 85765396856856) (lf 999917876880851032) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 14630469684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 1117012562409242714) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 127555697999884) (lf 3244301) (lf 3244301))) (node (node (lf 53328528793625) (lf 7527046286976412385308) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691421857) (lf 136351656640566) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025179345) (lf 1130496975293464602) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 7305766418486741418004) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3424633) (lf 882806692772347936) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1026915279751774252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 123158187999296) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906480301) (lf 16443572408) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 102263910383674) (lf 1044931881982099498) (lf 1543675923)) (node (lf 532529) (lf 9150611975841031946284) (lf 532529) (lf 532529)) (node (lf 14966972619) (lf 1117004866230616140) (lf 14966972619) (lf 14966972619)) (node (lf 25233924184) (lf 1044917586317459468) (lf 25233924184) (lf 25233924184))) (node (node (lf 8043618172539877081226) (lf 109955995041816) (lf 1044957172092092478) (lf 8043618172539877081226)) (node (lf 105016045559979) (lf 119853881704500) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107521051) (lf 1130488178260787212) (lf 6107521051) (lf 6107521051)) (node (lf 3227927) (lf 1044949472155140108) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454621) (lf 6863008536317934354460) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 1026920779055136822) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7181492323) (lf 138001058627616) (lf 7181492323) (lf 7181492323)) (node (lf 3260741) (lf 6125039690877872898070) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 882806692101259286) (lf 548883)) (node (lf 12013854883) (lf 8412580074508629049372) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 900822187169611834) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 134705745002532) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6346382602072256233604) (lf 9329000472) (lf 7969786163542802956324) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 1026926276613275712) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 202317522141232) (lf 138004280164422) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10470203538) (lf 112157300195339) (lf 1044949474571059248) (lf 10470203538)) (node (lf 837769598262853778) (lf 981886979388424244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085524113) (lf 15301689444) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007277) (lf 6493992581253686394892) (lf 2007277) (lf 2007277))) (node (node (lf 720662262378037388) (lf 109956934729752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211743) (lf 837769593363054646) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701915) (lf 134702523645972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 6272631656766815633428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 6125039693076896153626) (lf 2483134469)) (node (lf 1026915284114751620) (lf 10469851164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 102263037804602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526599) (lf 1130507971483648042) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 1026915279751708683) (lf 1044942876695887908) (lf 1302673)) (node (lf 3288719399) (lf 9150485875051465343020) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 981894677043822664) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 134705745477726) (lf 2056419) (lf 2056419))) (node (node (lf 12215107735) (lf 1032203) (lf 1071964475802632260) (lf 12215107735)) (node (lf 101717107859607) (lf 981894675969933364) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 126450951569494) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 8191120057635816423436) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 119853881704472) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 900819989488533558) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610177917086) (lf 138001058545686) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375413) (lf 7010555462912068419604) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3375473) (lf 828752502127362080) (lf 319495)) (node (lf 126456052433063) (lf 1116978477548781596) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912455614661) (lf 1116994970625966138) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 1130525564072607792) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436219409) (lf 918834388870463542) (lf 7305766428382346068006) (lf 5436219409)) (node (lf 12819226791) (lf 1035922479141011500) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 1035940071327055948) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7453151215494289850380) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008792731) (lf 85770362912792) (lf 130857454469230) (lf 102815008792731)) (node (lf 136352328261814) (lf 868404) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987498056) (lf 1117015860944126048) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162383) (lf 1044939576550342668) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293661) (lf 8412490002516081475612) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 1026920777310191670) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490593) (lf 1130511268944838682) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309887) (lf 7453367392674450538516) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1400971) (lf 3539321) (lf 127555698163744) (lf 1400971)) (node (lf 102816082649251) (lf 7379517379178834346028) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564335817) (lf 136352327729216) (lf 14564335817) (lf 14564335817)) (node (lf 8523735147) (lf 1130512370872401982) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403094675) (lf 12885426187) (lf 1071957877793341482) (lf 10403094675)) (node (lf 106114751766673) (lf 1116987273641803820) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 15435874390) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185305) (lf 6272586616372495335436) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214830107) (lf 125351036878872) (lf 8781560015069509140550) (lf 2214830107)) (node (lf 102816351084699) (lf 123152416636980) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1130496974353940492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 6051207677487115059220) (lf 3424537) (lf 3424537))) (node (node (lf 1008911880453079196) (lf 819740899860201500) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294659) (lf 100064014712886) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1130517866417356832) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7010501420816051503126) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3227993) (lf 127555698081814) (lf 1204357)) (node (lf 8338730055520019054755) (lf 864776898818342940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8412634134196832010298) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 134702523793446) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 10469212171) (lf 882806693040783396) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 8043645201829859950636) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1130525565817438282) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 704523) (lf 1071984266475061296) (lf 1237015)) (node (lf 169328347742228) (lf 102263037575220) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322190992) (lf 136354877866086) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826438225983) (lf 7969732107153134878732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 846764701413179532) (lf 14630469656) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823216705583) (lf 7527136373262611120182) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364418639) (lf 1103496267847827476) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424553) (lf 7231862348601457147924) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 1044923084815204378) (lf 4630814725)) (node (lf 1368103) (lf 1035913683047989276) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 981886980462428218) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 1130517867088445482) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 94566456066059) (lf 828755801064947750) (lf 1433739)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 1117002666804592712) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 138004683096174) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233367) (lf 7114244107) (lf 1071965575314260038) (lf 48930482233367)) (node (lf 100617327796375) (lf 109959619084340) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 8412724223781565628506) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 123153758814232) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 918834386655871030) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338081) (lf 1130517865746268182) (lf 6510338081) (lf 6510338081)) (node (lf 3506485) (lf 882806691967041556) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13422952580) (lf 3482023) (lf 7453250305681208459296) (lf 13422952580)) (node (lf 19864535076) (lf 837764092583641132) (lf 19864535076) (lf 19864535076)) (node (lf 119311039013063) (lf 900825485704495168) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080077512) (lf 134703329247300) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14026940557) (lf 918836587893719098) (lf 7969876236634862157862) (lf 14026940557)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 981896877409255500) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 1044916486805815308) (lf 16712130791) (lf 16712130791))) (node (node (lf 120409073885339) (lf 918828887084204056) (lf 1044942878440718398) (lf 120409073885339)) (node (lf 16644571321) (lf 123151745466420) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007624) (lf 1035953267077333092) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 8191246158425383026700) (lf 3293455) (lf 3293455))) (node (node (lf 87046200935750735069642768) (lf 864776894657495068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115557105825) (lf 100064014549046) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564909264) (lf 1130522264061280282) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408193) (lf 7674755343157132083220) (lf 3408193) (lf 3408193)))) (node (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 1044953871543894048) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 8264961094718503436332) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 105561572687936) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130525565012131902) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 1026926274868150279) (lf 1044949474168406058) (lf 12013723795)) (node (lf 864788446912544912) (lf 864791188308672564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223439) (lf 123159932829786) (lf 6510223439) (lf 6510223439)) (node (lf 9445854497302812360888) (lf 7231817308207136849932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888187405) (lf 100061329932312) (lf 1071984267951456326) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 1117018059967332404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021967331868826) (lf 1130507969470382092) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244315) (lf 7010438369321756573716) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 7084387479601361141788) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 105565599039546) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1130534359092019232) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 828753600967917590) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 7010555464011580047382) (lf 286725)) (node (lf 6644097059) (lf 837755299711893532) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 8486367067296275890234) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425509) (lf 1130511269615927332) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 95118293082253) (lf 3539327) (lf 7674611236765148987428) (lf 95118293082253)) (node (lf 24741897609229) (lf 7379535393577343860780) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 9150566950839874437184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 1130514570298343492) (lf 16040902830) (lf 16040902830))) (node (node (lf 1220629) (lf 918844284475113544) (lf 972878686393663536) (lf 1220629)) (node (lf 3959857203) (lf 1008906378532012084) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 14630764634) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 1044919785340747788) (lf 2056379) (lf 2056379))) (node (node (lf 88521223397525) (lf 981886979388424216) (lf 8781623070961850581072) (lf 88521223397525)) (node (lf 12953559213) (lf 7527109351664846848054) (lf 12953559213) (lf 12953559213)) (node (lf 745501) (lf 1130488178797658132) (lf 745501) (lf 745501)) (node (lf 3178785) (lf 6051252713483388846100) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3342685) (lf 7969849206241004863510) (lf 1597579)) (node (lf 6778363941) (lf 918820093004709916) (lf 6778363941) (lf 6778363941)) (node (lf 1026932878649893058) (lf 119859250413626) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777123) (lf 1130517866820010022) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 253963) (lf 94561490010119) (lf 127555698196516) (lf 253963)) (node (lf 8707709976289488486564) (lf 9150449846254446313516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 119860189937736) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007267) (lf 138004280246352) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546404981246148614) (lf 15301640203) (lf 127556101013566) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 1026926274868150324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 1008926169741606998) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 8191102043237306908684) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375612447) (lf 16643981336) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405495) (lf 8412580088802280210486) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 1103512760522489876) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 7010510426915794632724) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 8781415875692177211418) (lf 10000375941)) (node (lf 100617059360931) (lf 8412724189696705167388) (lf 100617059360931) (lf 100617059360931)) (node (lf 126457663258823) (lf 1008908579568877626) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076843046387410583718) (lf 134702523875376) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 927837191354318986) (lf 105562444922932) (lf 909828290939273254) (lf 927837191354318986)) (node (lf 11879702699) (lf 126455380754476) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697804) (lf 123158993305676) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 125351439925259) (lf 999913478834339920) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 1117004865827602484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 9150612001129799385178) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 909828289194442764) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 6715389547731715719196) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 125356540198966) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510288929) (lf 1130491477735243802) (lf 6510288929) (lf 6510288929)) (node (lf 3391803) (lf 127555698065428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3252619) (lf 7969786161343779700768) (lf 1138699)) (node (lf 58827831877675) (lf 94563771777068) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012103) (lf 918839885556187200) (lf 15638012103) (lf 15638012103)) (node (lf 1630361895557480490) (lf 138002669437008) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14027071633) (lf 1008908577555300359) (lf 7231916403891613597738) (lf 14027071633)) (node (lf 401453) (lf 1008900881645305900) (lf 401453) (lf 401453)) (node (lf 14966989007) (lf 1035940072937799756) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 7010438364923710062604) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 8043492070650799079562) (lf 94565113888792) (lf 1044949475510583358) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 1008926169741606964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 1103463281961631756) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 8191264172823892541452) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454623) (lf 1026906483658752028) (lf 123708011454623) (lf 123708011454623)) (node (lf 7121298999747529801888) (lf 981884782781349942) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 1130494776672829472) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 1071984264596013076) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3260753) (lf 7969786155846221561878) (lf 286731)) (node (lf 12013838499) (lf 105563585773596) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 7527172404258653405242) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474179749) (lf 1130517866685792292) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479093893) (lf 196619) (lf 7231916400593078714404) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 837764095804915756) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410282221763) (lf 1008911876761583680) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449747505) (lf 1130517868967493702) (lf 7449747505) (lf 7449747505))) (node (node (lf 10182836931262867980292) (lf 13690830859) (lf 1044939578966261808) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 864793387331960884) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 136354475212896) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 7305631306099873546252) (lf 2105589) (lf 2105589))) (node (node (lf 103914386186381) (lf 1035933474257109016) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 1567305452923486236) (lf 1130494775867523092) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3326241) (lf 7969714097152671875092) (lf 3326241) (lf 3326241)))) (node (node (node (lf 873787397950750852) (lf 3277151) (lf 1044949472826228758) (lf 873787397950750852)) (node (lf 125905692565637) (lf 123155772080156) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649892996) (lf 136351925076026) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 131407277777063) (lf 1130534359494672422) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647199) (lf 11543085067) (lf 7674701308757696561188) (lf 647199)) (node (lf 8707709976289488437388) (lf 8043681230626878980140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448781) (lf 13422641224) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 138004280311896) (lf 2023651) (lf 2023651))) (node (node (lf 100066162565266) (lf 868363) (lf 936856486981271620) (lf 100066162565266)) (node (lf 105015777091751) (lf 918844280247222324) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 123153758814294) (lf 52232775720983) (lf 52232775720983)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 7114244120) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 864791192469504054) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373598) (lf 1103472078725873686) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440941) (lf 6494019607249497178132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 1044943975536443418) (lf 13221666949)) (node (lf 100067236438178) (lf 1026906485403975708) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933166964805) (lf 1035930177333149754) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608659657) (lf 1130514568956166192) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5435957261) (lf 8456142859) (lf 127555698212902) (lf 5435957261)) (node (lf 11745452199) (lf 981879282807259180) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 136353133035596) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897477251082) (lf 10469212184) (lf 127557845844056) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 15033172020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 119855224012890) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260685) (lf 1071957875780075532) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732825) (lf 94568469331996) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691389105) (lf 12214845494) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 1130500273828397082) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211583) (lf 7674701299961603538964) (lf 3211583) (lf 3211583)))) (node (node (node (lf 614411) (lf 3449251) (lf 891813892027105312) (lf 614411)) (node (lf 90068884532267569981440010) (lf 1035922479140732972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564270277) (lf 125357211287616) (lf 14564270277) (lf 14564270277)) (node (lf 130307430383788) (lf 16846225592) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1812111379) (lf 918839882200645639) (lf 855785095679164458) (lf 1812111379)) (node (lf 401425) (lf 1026915281496997932) (lf 401425) (lf 401425)) (node (lf 16040714443) (lf 14630469718) (lf 16040714443) (lf 16040714443)) (node (lf 141303956300009) (lf 8781325796003048243212) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1286173) (lf 426008) (lf 1044943978355015748) (lf 1286173)) (node (lf 105015911276715) (lf 1117012562409111604) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905995) (lf 1130491476795719692) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277079) (lf 1044953870201716748) (lf 3277079) (lf 3277079))) (node (node (lf 123708011454609) (lf 7084369465202851627036) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 1035927976967716918) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181459491) (lf 1130507970812559392) (lf 7181459491) (lf 7181459491)) (node (lf 3342661) (lf 828750302432985110) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 891813891356016662) (lf 548899)) (node (lf 15235080355) (lf 8486367050803601473564) (lf 15235080355) (lf 15235080355)) (node (lf 11953940561512800755716) (lf 900822188511789114) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003056068993060733092) (lf 1130534359360454692) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7526974222789667537028) (lf 837755296490422283) (lf 1044931881579446308) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 7527136367765052981292) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300426) (lf 1035933475868033088) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 24696717360) (lf 1130534361642156102) (lf 24696717360) (lf 24696717360))) (node (node (lf 10000416900) (lf 1117004867103031372) (lf 8781587024572645507120) (lf 10000416900)) (node (lf 169328347856932) (lf 1026922976333217844) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322191048) (lf 136354743648356) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 828752500785184780) (lf 2007229) (lf 2007229))) (node (node (lf 846764701413228692) (lf 13690830872) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823350956087) (lf 9150422830154240180278) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701911) (lf 138001058529300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 6493992585651732906004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 828750302701420570) (lf 4630618117)) (node (lf 125355399856260) (lf 136349911810076) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 8265123232001670463546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 1130511270018580522) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 94565113888779) (lf 1044943976207532068) (lf 1433745)) (node (lf 4228259887) (lf 900814491930394668) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 1008916274808094792) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056403) (lf 138004280361054) (lf 2056403) (lf 2056403))) (node (node (lf 100066162565266) (lf 119852807929867) (lf 972886383511928902) (lf 100066162565266)) (node (lf 135802102669479) (lf 1008916274136809524) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 126452293746774) (lf 65426780905495) (lf 65426780905495)) (node (lf 3252619) (lf 1044928581433901068) (lf 3252619) (lf 3252619))) (node (node (lf 10805829783) (lf 119855223881752) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299327662) (lf 112162400469046) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 7969786154746709934100) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3408241) (lf 1044925284241145888) (lf 581639)) (node (lf 1035927981531652258) (lf 85770363551772) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 7527172407557188288576) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 134705745100848) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187981) (lf 981884783653765174) (lf 7674701309857208188966) (lf 1187981)) (node (lf 16040452263) (lf 94565114232876) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 112157300277324) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7674512144379207122956) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194837147) (lf 94561490010136) (lf 7305793463174249873470) (lf 120407194837147)) (node (lf 136352328261814) (lf 16643981364) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210438467608) (lf 123153758896224) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211535) (lf 7453367388276404027404) (lf 3211535) (lf 3211535))) (node (node (lf 35736342700049) (lf 8486276978811053899804) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744801) (lf 1035927976699150390) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709622460577) (lf 1130512368456482842) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326271) (lf 7674728321559367811092) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1663115) (lf 3187075) (lf 1044939577892519968) (lf 1663115)) (node (lf 6862972516324592599178) (lf 100067101294636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 12885934144) (lf 15638077641) (lf 15638077641)) (node (lf 7449960527) (lf 1130514569895690302) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 12886040640) (lf 7453367404769078444074) (lf 12013707411)) (node (lf 864788446912544912) (lf 94566456573996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8781650092566125297862) (lf 868438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956185273) (lf 6493947545257412608012) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15944730714125) (lf 7113965592) (lf 1044949476047454278) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 1117015860944044084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1130500272888872972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 6124994653782087483412) (lf 3490073) (lf 3490073))) (node (node (lf 8265006124671624773776) (lf 8043600157037493141532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033730115) (lf 1116992771602710582) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130525562998865952) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7969732112650693017622) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 1071957876451164182) (lf 1335429)) (node (lf 1351717) (lf 109961632350236) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 8486421110491804434490) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 139275) (lf 1026906483658555399) (lf 891813892295540772) (lf 139275)) (node (lf 103915460059277) (lf 8265006130714777223212) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 8486421118188385828936) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 47830836387863) (lf 14630469639) (lf 882809992917844030) (lf 47830836387863)) (node (lf 1499191) (lf 900825483422728244) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 15436071014) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563640414) (lf 1044925282898968588) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 15033171992) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 105565330604086) (lf 69823216672815) (lf 69823216672815)) (node (lf 105784551419033653416149022) (lf 1103500665894404116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 7305649324896429572116) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155205) (lf 3359079) (lf 7231862351899992031258) (lf 1155205)) (node (lf 6912532515) (lf 8412697168098940895260) (lf 6912532515) (lf 6912532515)) (node (lf 127007486189767) (lf 9150566947541339553850) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1103500667370799146) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 94567329153068) (lf 828759099599880230) (lf 1695883)) (node (lf 7449468971) (lf 11543429164) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323533) (lf 109959619362888) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233365) (lf 8456421387) (lf 936859785516154954) (lf 48930482233365)) (node (lf 105015642742935) (lf 13690830900) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1008926170412744794) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 125351439925272) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 918834387998048310) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332690018385) (lf 1130525562327777302) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 891813891221798932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13422952580) (lf 3539313) (lf 7010555469509138186272) (lf 13422952580)) (node (lf 19864616998) (lf 864785690750517292) (lf 19864616998) (lf 19864616998)) (node (lf 128107132035271) (lf 9150485886046581620800) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030076604459) (lf 134703463465030) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1319057) (lf 12482723851) (lf 7969885243834116915238) (lf 1319057)) (node (lf 35737416622125) (lf 8412697176895033917484) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 8781316788803793485836) (lf 16712130743) (lf 16712130743))) (node (node (lf 102815008776339) (lf 11543085080) (lf 7674737351848366751806) (lf 102815008776339)) (node (lf 1531963) (lf 125351037157428) (lf 1531963) (lf 1531963)) (node (lf 15034163400) (lf 125352782151780) (lf 15034163400) (lf 15034163400)) (node (lf 3326223) (lf 1044943974596919308) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820304) (lf 900805692213329948) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288670369) (lf 8265123229802647207990) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976446263456) (lf 1130525562596212762) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440961) (lf 1044949472692011028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 1071984265401319456) (lf 81000833945388945089052676)) (node (lf 837765199679471754) (lf 8412535047308448284716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979623499) (lf 8265123235300205346880) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833839) (lf 134705745215550) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 1026926274868150283) (lf 855785096081817648) (lf 14161207443)) (node (lf 105564995960976) (lf 900819985864507444) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 125358956118106) (lf 5436448841) (lf 5436448841)) (node (lf 9445854497302812229816) (lf 7305604284502109274124) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2214830101) (lf 1035927976698888216) (lf 1044949476315889738) (lf 2214830101)) (node (lf 9224227823600260169882) (lf 125352782102580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331803290) (lf 1130512367516958732) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277083) (lf 1044917586854330388) (lf 3277083) (lf 3277083))) (node (node (lf 2617548835) (lf 7527109337371195686940) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 864793388808405050) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 1130494776941264932) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195211) (lf 7010510428015306260502) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 7231916392896497319958) (lf 548869)) (node (lf 3422904355) (lf 9150422815860589019164) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 864793390150582330) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681061) (lf 1103490771363348516) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112710479126669) (lf 85771235328007) (lf 7969759141945038684196) (lf 112710479126669)) (node (lf 26941055082509) (lf 7527109346167288709164) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 981890280339488832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 134705745264708) (lf 16040706222) (lf 16040706222))) (node (node (lf 29139004497941) (lf 13422362631) (lf 127555698294832) (lf 29139004497941)) (node (lf 3959873587) (lf 1026920777309929524) (lf 3959873587) (lf 3959873587)) (node (lf 114912858317001) (lf 125359358771296) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105595) (lf 8781343810401557757964) (lf 2105595) (lf 2105595))) (node (node (lf 88521223397517) (lf 102261695397912) (lf 1071984268622544976) (lf 88521223397517)) (node (lf 12953559197) (lf 102266795671606) (lf 12953559197) (lf 12953559197)) (node (lf 794701) (lf 1130491477332590612) (lf 794701) (lf 794701)) (node (lf 3211553) (lf 6125039689778361270292) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3162463) (lf 1044939577221431318) (lf 1335443)) (node (lf 6778429477) (lf 918820094346887196) (lf 6778429477) (lf 6778429477)) (node (lf 918844288368394372) (lf 123157785346106) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643239) (lf 1130522264866586662) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385035) (lf 837764092583575559) (lf 1071957877390688292) (lf 385035)) (node (lf 8707655931444491223180) (lf 864785694911365164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996941) (lf 123158724870216) (lf 5167996941) (lf 5167996941)) (node (lf 2007251) (lf 1130534362313244752) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279848181766) (lf 15435874311) (lf 1071961177267748926) (lf 84023517546408279848181766)) (node (lf 105015777091763) (lf 1035933474257109044) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569875) (lf 1026940568519524438) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 828755799320117260) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 1032216) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405487) (lf 8486367065097252634678) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 1130534358286712852) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 7231871355800711905300) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 828759098794573850) (lf 11074117765)) (node (lf 127005338427555) (lf 8486511165991677591580) (lf 127005338427555) (lf 127005338427555)) (node (lf 126457663250626) (lf 1026922976736215098) (lf 126457663250626) (lf 126457663250626)) (node (lf 9076870068535266164902) (lf 138001058758704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187857) (lf 109955995041799) (lf 936849888703545382) (lf 1187857)) (node (lf 11879702695) (lf 11543593004) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 125358016593996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 6272559594774731063308) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738740763) (lf 125352782102539) (lf 127557308973136) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 112158642372660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 1035947768177016922) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 936849886958714892) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 6862963500321660567580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047604256) (lf 126456051843126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510223393) (lf 1130493676758532122) (lf 6510223393) (lf 6510223393)) (node (lf 3440955) (lf 1071957876316946452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3375481) (lf 1044931881311010848) (lf 106507)) (node (lf 58827831894059) (lf 981879282806980652) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311039013061) (lf 12885606464) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676941) (lf 134704671424600) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1026922976333217799) (lf 7674638261661448142890) (lf 14027202705)) (node (lf 4362477613) (lf 1008900882987483180) (lf 4362477613) (lf 4362477613)) (node (lf 16040730831) (lf 1117004865827848268) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 7305586270103599759372) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043618172539944263818) (lf 94566456066072) (lf 8191327250706466537534) (lf 8043618172539944263818)) (node (lf 1414164371814563866) (lf 1026940568519524404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087627) (lf 1130484879725854732) (lf 6376087627) (lf 6376087627)) (node (lf 3162391) (lf 1044946173620207628) (lf 3162391) (lf 3162391))) (node (node (lf 106113677893777) (lf 1116978477548339228) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 1008906380545622070) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1130496975696117792) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 6125012669280108625942) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 1044931880639922198) (lf 548875)) (node (lf 15235063971) (lf 864776896133988380) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 109963645616186) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1103500666968145956) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 7113736199) (lf 7305703376888051138596) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 9150422824656682041388) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416439491) (lf 1008911878103760960) (lf 120410416439491) (lf 120410416439491)) (node (lf 24696963152) (lf 1130525565549002822) (lf 24696963152) (lf 24696963152))) (node (node (lf 85771907383428) (lf 981896878281670732) (lf 1044942877501194288) (lf 85771907383428)) (node (lf 12550824099) (lf 900822184887795764) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 15033417824) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105581) (lf 7969714092754625363980) (lf 2105581) (lf 2105581))) (node (node (lf 88521223348365) (lf 105561572507672) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 8412553067204515938358) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1130496974890811412) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 1044923084412551188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1044957169407737878) (lf 1089541)) (node (lf 94569074278532) (lf 125354795368476) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 12483280954) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1130500274902138922) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 981879282806915079) (lf 7969849213937586257956) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 8265042159511796252716) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 136352864600136) (lf 5167947789) (lf 5167947789)) (node (lf 2023635) (lf 1103512765085892696) (lf 2023635) (lf 2023635))) (node (node (lf 10604437650) (lf 16643981323) (lf 972885284000301124) (lf 10604437650)) (node (lf 105015777091735) (lf 13422362676) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1035953265466703958) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195139) (lf 7674611223571009454092) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 1026940568519524376) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 7527172402059630149686) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708908190) (lf 1130494776001740822) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 7453250299084138692628) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 8781541976481743814682) (lf 13221798021)) (node (lf 126455515504802) (lf 1035913683316555804) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933703852103) (lf 1116994970223198266) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835915977) (lf 1130517867491098672) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288604689) (lf 9329164340) (lf 1071957877524906022) (lf 3288604689)) (node (lf 12819226795) (lf 1008900880974135340) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 13691240524) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897410068490) (lf 1026906483658555416) (lf 1071975470918910040) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 15301640244) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769369) (lf 1117012562812010586) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 7453340366678639755276) (lf 3293453) (lf 3293453))) (node (node (lf 53328528777241) (lf 774704903586414620) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389089) (lf 981884780365398070) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 138001058578458) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244351) (lf 7969849205141493235732) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1155211) (lf 3473785) (lf 936849888300892192) (lf 1155211)) (node (lf 102816082665643) (lf 1116987273641361452) (lf 102816082665643) (lf 102816082665643)) (node (lf 15638012101) (lf 126456722931776) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 138004682702958) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 918839882200645643) (lf 972878685991010346) (lf 1812127763)) (node (lf 4362477585) (lf 1035922479409578028) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 15033172054) (lf 14966972615) (lf 14966972615)) (node (lf 141303956299961) (lf 6051225687487578062860) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236565) (lf 5771788312) (lf 1044949475913236548) (lf 18143888236565)) (node (lf 105015911276699) (lf 119855223881780) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 8781623033578455236620) (lf 3293463) (lf 3293463))) (node (node (lf 864779649745649808) (lf 7527091322972686172188) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 1035927978309894198) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023779) (lf 1130512368859136032) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 1044923084546768918) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 936849887629803542) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 864776897476165660) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 112162668904506) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 1130496976098770982) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 864776894657298443) (lf 8781442902787499622436) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 105564659515436) (lf 103915460059301) (lf 103915460059301)) (node (lf 981896882577490058) (lf 105561572851776) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 1130517869235929162) (lf 974947) (lf 974947))) (node (node (lf 85771907383428) (lf 112158642372619) (lf 1044953872617635888) (lf 85771907383428)) (node (lf 169328347856916) (lf 102261695397940) (lf 169328347856916) (lf 169328347856916)) (node (lf 8265082710607389065360) (lf 15301853284) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941693) (lf 7010501415318493364236) (lf 1941693) (lf 1941693))) (node (node (lf 846764701413228684) (lf 1026932871938015256) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823350956063) (lf 837769594705231926) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364451415) (lf 1130507970007253012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375401) (lf 828752501322055700) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 7305631313796454940698) (lf 2483200005)) (node (lf 1026915284114751620) (lf 10470015004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768226848774) (lf 8412697184591615311930) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 1130512369530224682) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 94567328989228) (lf 1044949473765752868) (lf 1695889)) (node (lf 7449485359) (lf 112161729380396) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1035937872572366920) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 1130534363252768862) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768341) (lf 123151745466379) (lf 999907981276201030) (lf 18143619768341)) (node (lf 135802102669463) (lf 1035937872303685684) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 136347495776342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260675) (lf 828759097855049740) (lf 3260675) (lf 3260675))) (node (node (lf 12819112095) (lf 1026943867054456856) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327646) (lf 8043699250522946633782) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338137) (lf 1130512368188047382) (lf 6510338137) (lf 6510338137)) (node (lf 3424565) (lf 1044931880505704468) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13490069637) (lf 3441009) (lf 828753601639006240) (lf 13490069637)) (node (lf 3288653861) (lf 1116978477951549468) (lf 3288653861) (lf 3288653861)) (node (lf 128106595147973) (lf 109964048269376) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 1130534360165761072) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805715085) (lf 100064887128118) (lf 7969849215037097885734) (lf 10805715085)) (node (lf 16040583343) (lf 1116987273641639980) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 8412697194487219961932) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647))) (node (node (lf 102814874558611) (lf 864785690750451736) (lf 7674728344649111994430) (lf 102814874558611)) (node (lf 16644513974) (lf 1032244) (lf 16644513974) (lf 16644513974)) (node (lf 12691900407449987383320) (lf 1117015861346893920) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3244303) (lf 7453376395475658784780) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293657) (lf 774704904928591900) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171377) (lf 100062672371766) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345441441) (lf 1130514567479771162) (lf 141302345441441) (lf 141302345441441)) (node (lf 3350935) (lf 1044942875622146068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3219847) (lf 1044943975939096608) (lf 1155085)) (node (lf 783720904639398026) (lf 819749695953223724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15638143177) (lf 981890277923536960) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 1130517868430622782) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 105558888153099) (lf 1044943976610185258) (lf 14161191059)) (node (lf 105564995961004) (lf 1116987274044571692) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 16643981398) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 828747003226963980) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1946378261) (lf 8456142872) (lf 1044953874094030918) (lf 1946378261)) (node (lf 9224227824150620029082) (lf 123153758814260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 134702523580428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 6493929535256949604372) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079184) (lf 8486322014807327686684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 7379562422871689527354) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 134705744969760) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 1044925283570057238) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 7231979443291280621590) (lf 1597573)) (node (lf 3557072931) (lf 8265042150715703230492) (lf 3557072931) (lf 3557072931)) (node (lf 112713432342661) (lf 918836585679126586) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 1130507971215212582) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 253969) (lf 85769020735495) (lf 936849888569327652) (lf 253969)) (node (lf 130303739125901) (lf 8412580083304722071596) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448843) (lf 918844282260521032) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 1103500669920936016) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832447000599) (lf 14630469643) (lf 891817192172601406) (lf 47832447000599)) (node (lf 34638307581975) (lf 12885426228) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229187940496) (lf 16643981418) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884563640382) (lf 828753600296828940) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 15301640216) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 864791189785149494) (lf 69823216672799) (lf 69823216672799)) (node (lf 105785658228184424664121374) (lf 1130525562193559572) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522857) (lf 7674584206371291693076) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1220741) (lf 3408231) (lf 828753601236353050) (lf 1220741)) (node (lf 6912598055) (lf 8486484144393913319452) (lf 6912598055) (lf 6912598055)) (node (lf 113263121064130) (lf 981886981804605498) (lf 113263121064130) (lf 113263121064130)) (node (lf 9076870068535266394310) (lf 1130522265135022122) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 102258474123275) (lf 855785095410728998) (lf 1433759)) (node (lf 4228243495) (lf 119858310889516) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 1117002667207360584) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1261056275853262868) (lf 119853881704459) (lf 127556906319946) (lf 1261056275853262868)) (node (lf 135802505322647) (lf 112155958018100) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 1008926171754922074) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 1044931879968833548) (lf 3449251) (lf 3449251))) (node (node (lf 14966579355) (lf 125352782102552) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 12214517814) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 134705744887830) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 936849887495585812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1638532) (lf 3359091) (lf 7231916398394055458848) (lf 1638532)) (node (lf 19864616996) (lf 900814488306352172) (lf 19864616996) (lf 19864616996)) (node (lf 14027399367) (lf 112163071557696) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545429098570) (lf 138001998348358) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1450129) (lf 12483387450) (lf 7969930279830390702118) (lf 1450129)) (node (lf 401455) (lf 981879283881033772) (lf 401455) (lf 401455)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 6124994649384040972300) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073901723) (lf 94563771711512) (lf 7969885257028256448574) (lf 120409073901723)) (node (lf 34638576115755) (lf 126450683002932) (lf 34638576115755) (lf 34638576115755)) (node (lf 16644833497) (lf 1117019159479009382) (lf 16644833497) (lf 16644833497)) (node (lf 3178773) (lf 8781541968785162420236) (lf 3178773) (lf 3178773))) (node (node (lf 87046201075363972919787536) (lf 10469408796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197695665) (lf 8412697182392592056374) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564909216) (lf 138004279803930) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473729) (lf 1044953870738587668) (lf 3473729) (lf 3473729)))) (node (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 828753601907441700) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 819749697295401004) (lf 1417261) (lf 1417261)) (node (lf 58829979639883) (lf 8412697187890150195264) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 138004280098878) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 105560230330379) (lf 882806693846089776) (lf 12013756563)) (node (lf 105564995944592) (lf 12214255668) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 126458467762266) (lf 6510223437) (lf 6510223437)) (node (lf 9187586568371679461560) (lf 7453178237092054122508) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214830093) (lf 100062672109592) (lf 1044953874362466378) (lf 2214830093)) (node (lf 12953559227) (lf 126452293746740) (lf 12953559227) (lf 12953559227)) (node (lf 1126020317460381850) (lf 1130514566540247052) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 828747003763834900) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 102265050841116) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8043645209526441345082) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 1130496975964553252) (lf 195719848542244) (lf 195719848542244)) (node (lf 3244363) (lf 8781397859094644441110) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p39155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3adc6e18e9d01de15bc0a5528f821a49dc944c70b0e121c1415482ad00e60b3c944528d821a1c2c3848705016202cc05a83b905e60354154928b855a4a26105827ca50f13ac2d947ef90ea1fba942c14b015e1de443b8754a50706dc38282c907a20ee2086c10d1cdd4a063c281daa4e303bc02892709d1302bc7448784a4ff1c14381927d80e2059a92ed25d02e201bc6c147938e161c1c38283b5077a0b241f7410d8e0a1e4c0868e57079a0ee405982f4a4f71c140db83cf0771043693a8e43021a0a0470a828315b2360a938c7530eaa1d5c39687310e6a1e143bc876b03b6052c2c8812295b3011c566c0d500b122c60de9246915f03c40964793816a49d4721810d0592395c1408e150506360c02380588ec31db442787928e731e1c1dbc8770ec104364578e6f079a395c08683b70e0a08c470a82571c5a1ce419683bc915f0434382873907710436086927115b11ce61db82d3059238b472b825704623852086c703116222bc08692751c8602cc0e281c1037a06dc75b8dc31bc203bc39c8e9d24063a542998acca4f321f442f4ad98e0607140e081bd1d6e370c6f0856f1d3a480c56c8e94a4ef0f347374ad98a662b6293ac705047301cc11c5273896612528f6c07523d91cee39d8794a4e31c2c3838703016602e406081c5037a06dc75b8de11bf6165c2c9856f24ba3a7424a89cf159e065c25985e0a4df00f402c526d90fe211e43c8846a4d70cbc096526981b20be292fc7050e06497a11cc2cf04f104369318dfb021a37840d38dc324ce39ba118c231003a08e2933c705065e0f3c1da410da4c637ec0ce80a5013e0edc56187050e0601c40b3816b030a05b40c3801b004e03a46d38d83006201ec3a587350ec608cc70a822702194996236805ea4c706743828703033e06846f08dc324c301c492fc0f902d53a2643a87528e7337846fd925d24b201a438587050e0615bc56f8a8b04ce27440a58197032a1de43be8045012e1cc439c849b0eaa200424180af07ea034474484bb1d4d49760b6816f02e2369c6c1925b808a024a92cc70309b6135c92bce9524063a721dbc3b724aa1d1402c52558e0a494e05980b5077949061698859841209321dbc3b71d7611dc92047418e822162928c58f0bc149063a2805e92b30fbc1dc47458e121acc35180410086185a2d6c6c7246a1c7a1dbcebb0e8a0edc9208eb10e0e1aac35192330dfa192c1978dc30b5a2a4c4ac82eb0276395c6fd82c9238916b675885ad1d4e113c2288e951d1249361fc84428b5b3ac438486b30d46493474a85ad0886185c927c01f005608ba926c44d1d12492e02191b88e8b1c0c1db8ae115ee0e2c920924b0d1e214c3a2887b0e46165c56b524b95663ac4384870309ee113c22884fd1d2a3a2455d920300861314924c0d500b9490692086511591490638487070e061acc35586a30c221be420e841915e62b8445c8abb092e11f474e43b7876e4902923c7050e064916038816aa4830e2c9208ebaa48713bc2d952419b863ac48cc8af524822ad43268af10bd61b2437388670e8a20f430f852f15b14906758854515b146663639198876f0cbc73743b5876e02fc1da5225a44a1f0a10ac213042a1afa90ac387242948d691a887aa47f021c264523d8d8e1c8291dc317247321a491bc8790f691cfe435873f0fba0f0a91ac74510ce1ba2919c6dd0d821c9c1a786fca46347c4016522f8e8a1f62916c047046548ae3698720a4531d143ec83c48f7f21f43df47b78f6e0f1439f87dca44f21ec912c87d0f6545e629f843122f1488e08f832290c7218c34f4775869e0ef23a1c7430ee9207e43e881ea44307ac2f1521f8e7e1f04191481190fa204290ec70506ee0de41878276a43721b43db5219804e00a42fc5217810e07a40cb521583ce021c0cb52138d661a948d45211859e09d2177c2ef03aa0f22907c2cd04ed147e38e868f10f621f442945158a2a02dc28f520d803600a4213520b841a082c900520986ee4804039820b059e09da14bc20b052e09d2903c0df00b1481623b805ea40701d4274840109311c06392870086f71c141c0837aa4031c141bd51ff870a1c628fec0b7018207c28fdc0dd00b547e600380030002133c227852f0866048c8fbc7f523eb213c3b651f3817a00b28f8c20d041e1afa8f7c4e9087d47b62758498a3d71be436d8446a3d303948f3c47300b5479606e81b503dd478e27980c4a3c303dc29451df837216aa8eec6db0dfd476e06e81b503e1476606e8058a3af0374236805a904f21d441341f981e204420f9c1f9016607ca8eac47500b9474e2ac8700a3a31b0438051cf8ba24736272851ca3971c1462851c981be01728e3c46f00b9471607191c387ba0bf28e0c875100d46fe16586888bb3176438c45cf8b9e1c622d6c4e308a60fe422045a98b5a03042d451b589c646d28dec1b90ba213942d751bb89c6117c22051b981c211a402d51b789c6117c21f51b588be14728d9c6cd0a9e1ba28d7c66b235d46c6772813b1ea146be35a86a7235b0e2438c51ab8d6a1a9c8d4c3870e31469e1688278a34b084413a51a38dce17fc8d0c869106b21e441a519f8cd61c628cec6bd0d5e06ec0de8346a337142c28980c4a3331b9c38f919790ce465643e887aa3271b3437451918dd21a6418a518f85ce1a5212ac211059a09528c6c2e70511) (q (ReplayFast.packedGroup 6 0x4ada935c2d70d0d389e07988b09c0b08241174d879b0e38146b3816f1ad538160bd81711b09361e6c38dc502ea35b26f1c059016e1a1a6b7c1c124d5227e0ce8d6f00364ac46f1926b113d378e1e780dd03dd35be8ec889f1a9b0cbc92a8058916f0c14970489fa59a36a40cf8daa8e63048407780eb1b091cb6086889f00a60adc6a680cf25b2389c03680af0ea61cb43a38731005e00f40208043251249d439a82571ade3814252807e8e6b378c9658d728e6322dc35586b31a9a043444f92d91c4e014c06782b700da02bc95e86490eae1cd43c881c90e121c1438186a300b2017c05980b5016e495406a80e107720c74944834f24ea4b74329846f0c2e16cc117802703f622c4121861d1c6e35f41418730a57b043495e805900be038423292dca57b043495e846508be4b7295ec745003e22dc38286b30d56018405980b5016e49541dc8441069e196c3204e27821a389c34692d69c4f227c45b810d0e121c0c35986ab0c924b9471392bd00ea126424a801f07f62b3426452bd8d1a3a5a902c0412409389e38487050e0602dc05e80c1018601641de83b9003e00f402080430e8a0d3c94484c90ca6125c96d8e2725794b9645b86ab0d661924086870301c201640308019003e00f4020847525124b6c95e8e2709c2126296cc7030996134c26c84df09ba4b5c74781c50b654b5e38192031d2e038422f8060a4f71c0c71c92031c6d353644f8d4d021949c6100861d0485499e43287909c4f4b647054de3850e0a0c6ff4d4d9a9a06dc1e780dd03de0164958801b248d35366a6805901c21a346f94d4d8082095c6f1489f821a0adc45b87051c4e49c46a681c1065e499c1da83bd077e02ec06182cf1c2e04b46bc8dc91bca067c974870b0e0600a407884991b1a0654711816f0cba227c52080af0ade1d4c714872d0b5e1e142da81dc9a9b22dc9388e27021a1c0c6d78d4d034206bc6f28e29237a4bba938c70500ca01a40358dc91c2e06f49384e27818e4b926a6c8b71b5e4b5c028810d25d20adc3828703015e1d4c3ab872d0e6a1e143b592ed1c2e35346f281b724f60f3c05a80c3076a0c7497385b303ee38a42968e270baa4bbe3468e249a9b353409b813b1b1a389c01f805f08ee38aa6a6d2d700a21c14381812102460c741da83bf03be16d42d48e290a6616442ca8e211a9a480c32e8e22a5db1c1403982cf04f209f494492eb803a2b32974c70309b2137471192031c414b9e02880af251e04a2972c0cb24de35c296bc0e901de4b5a971c0d3015d4b8618a922506c94b7e43e87c2a5bb1a3475252db8c3a3a4a96cc27f050249d471c52d79162372296ac31525a748e437352d18b663902967c50d03ed4b360d081a71b89497e3818dcf24be39a2965c2811add497e92f927e8f6b1ed418a52c99c461874745474990ee1d22963d19510654b1674692bf1d4149e634f927910654b0e43b87a0a58307ac1f752bf89de4a6295ecaef0ce62bc295dc19f02e202bc03e92b98ea621d43a352b780de00f404952b58e0a31343398c4aa567016c958c70b007a00fc0cc527389c249ca957c4d909ba3a2a39ec7f9015e1cf43ae52ad8eae02ba955c68d1c754aa61f980af086a1d5c953c8650fe51e563ca882f0fed4a9602980551c4149ce037870324e54a861fb853308714a6638185b2a4e3491c167802704f9497e0f585ae9c631c0c26c84dd1c9a480c7254d7980e2497a4acd2031d1d22de4ac928924ea4a64718810d25320b4c38587070e0a01ac95088b707de0ed41dc831d067a02cc0ce81c5037a36cc6f59271026e016401f8d94916f4a84086895925324a241698705036e0ee41de831d067a22dc6bc4e5f8082475245bcdb3254a069c07788b69b17016401f80411b1522de02880cb05060af403588b7254e031426580af0eae1cd43b581290d1a399427284e31cd214cc72f52a781ca1a3473248b780ea22dc32e8e60a54b373c923927f2547006c0f38058a5434a64723529f807e016294ec07525371384062529985a60cb492a929794aa093294ad28f015d4a3694680aea52721943b55271856e36cc6f58dcf00a203bc067812124e24a3e3b588650ead4a363ac91f502414a163468dd8a4ef01a40358dca92b349dc4ac525b80de063c92d476790ea1d9a4acc03d12b149de059926ea4e336cc734805109be02ba931c2d3065a09326d3c0b314ab007402c477d909e1df2398c2bd00d61c0c26c865d15be09ac3d087310eaa02bc0678dc50ade37d24acc2d30e0a0ef419680590e161c1c38280b301ae2562086c10d251a49ba133c18724fd043608680b924ed04366c1810d25124a0c6fd80c90592019c3858709251e390c155928524ee07140e081bd1d6e370c6f0819702e2099c09b8da684cf03bc028925924c649c405782b91c5a093418e81210ece1da439687310f0a1de40ed814b0292164c1338a54a4ef043494482c90e0a49da6d3cda70096481a942c10d25120b24382928524ef49dc1dc52859b06043494492831bf6009c4588de102e24a3c721870b0e120aac1048e2d0572014c01580c924c6019c38180c1038a070424c8eb71b863a7492c80ef0ade4a12948c8770ef14a3e6c1810d25124a0c6fd80c924c60b24033827f0e0a1c0c148827d1c2a009c0158033116237840b8807b0e8e1cb43bb928f077203040e281c10932) (ReplayFast.packedGroup 6 0x6dc6fa53578cba4d42240c2bb06c2004c00a814f090209b29aac58502914d4e1408a90a6a315ac61d534f8a664b9a957d2af1d2a135474e534d9cf6070c6da534b8ea602ba541c3c106c22a0a9a4d327056a38ca9a3d34705820b0c70f53479c5a0afc741495992b23a6a9a2c7031c6638e438d856f1a9115a638187050e360d842b48c3ea687197461d53419b861c0c35986ab0e0a09b462587a10c9221dc90187551b721364057533f837207146f6486190f2218434f533d9bba06e46e253258e061c14992838d072a30fa99dc7030e0a2e84643839917fd4ce62cb8bfca66f0f7470e533587f2109a999c67317dd4cc61b083a0a65f0304996c0bf0d0d3ad605f80b90e0a07ec1008eb4a657390c9448e14a6531c1c035806700da379c6b98e3924f649cc29985e11c76170449b532785760ac472452598c7a1a2a26fc4df24b14c96381870517ca0e3c5c55323909e1f42990c0bf05f94c7e26b80aea63b325c603475b8eb609a43d2c82f0f494c6e0789318a62f4c5c6f0528984164a2298cc1c3025d4c5e1b08e42a62b041c588531381e24c3a3f4c8650fd14c4610582a8a61f06d409747f98fae1fe2985c3cd05f94c260378705052609e2983c2cb0d0d4c1613392ffa4724bca95cd2b9015d4bee023829925ef082c11752e18eaa02ba8e0c0af0a0a47043a952a39c5e0d847244d3780e634da944c70500e60a4413d52638412498a941c36104d1497e16483b8930f02fc4c3525580d609a291dc9ad015d1ed643c87b49cf3491c079819a9bd70b8c1e44de3871e0f0a6e7c70b0e121c1415682ab1b0b0b1413e4d378e0a37aa5c0c7e10dd61f8c43947c590f21f12594d2930f11261e05982fc82cf261c6e681671b0a00fc02c80b501c2378c6ec868d1bc1292e01f91d8937b0c1491d498782ce36144bfc03f240d25d618283170f7a1f8c4398266916f038c17e4893901e1f5c3a8489189c6223e1fc843e8e9f012c08a47318f4a20bc3a7439b90d61f7210fc38f116d059e0b381050e5a1c2c0cc92b11599059e10f81670e0a2c5c5c08b2912ea373c1c7835b1ba20cbc6d481391bbe1bdc6ed421f82ce373c10f89750736371c6ef873107ba037c6e28061027a11dc6ed47318e161c1c6e68257111e372210fcdcf020a059c3858707043e041c1cd8dc7044e1cc46e682571b92377c447c333065a36a41f5813901ba376c3b6c47700c11cc638583dd01be065402c874514950e6e6e781051a6e25fa10fc705130e087c6e4839b1b8e22dc1c5897e8737089c12b89bd1b9a1d14903421f91221c144c38893111e27046e78167020a0c74199832d1b5237440d6873107361db442787a312fe371c10f822304d6372c6f5c211059a09f24bfc70b0e0e25fc082870b008e06645f4cb530e5b268c0838a3282cf059c3968be91791362e2da85a89a670b1c1264be9873234825d4c7b90f3b216c3ce4b61803600f40cd8168961303cc44f924693673a240ee49ad909e1d624bfc05901be03741f5489f81664a7a3ecc0f102611f0e16592d88f270b1c42c416782ce1cb63828c2a82cf059c396821d116e2c22396c7930e0a1f640b387c30e5a06f41de82cf17520f343858709054a2c2453f830504464b82396cba9079a227c16b872c913f1c0c5f18bf30e0a0ef40e293071bb91f0e3c987d902ce2ea4382897f25f6373c97b81bd261237ac1de80c324bd1e4e72c816716124bfc0b38bf30d461acc384830506ca1f0c43e87b310ce0c5418b821d044e2fa4309826717e21bdc4bf81391cf1099e36386e682cf1f6418389b3043a059c9708b2882cf26cc0b38e590f26373c0db92831162099c013801b251208ba3c9c793037a373a0b3c70502ce0f344d683bd05ae4c14396cdcd113e1cb24d6c16724aa0f3c4d9821d037a07040e28dc51b5237744d681371b15059e4d992ff1ba234cc72483dd254601c4381870502d62d840b352a3843a02cc0df8e7b135a4c2c6c54b618e16009c00d80f316c208ba699c0710e161c0c383870505b60fac0d9816b2546059a5b0c2a10335208643c882093673484369830726222d841b287c30f8e1f2c43e886d0fc61ecc3e08885062a0c8411382411a6626cc3904d33a4561a8c359870926264c3c3818d470b2e34ca989c7031a86165c698530f8c96184a5b0cd2116c248ac987887e96c31c0c5b5859716c14c4636986e710d24c3e43c87c525b94c3622e8518a61701049855305916249546a6c01b00b134de6c283cf1b8a04dc6d480411a991f6698283070fb126ce6b187031a96165c69b49ad8e0627044d9859713594c2e09b91d91bd94c263818be317e64c1e2cb8bd6a60b2c2418287d986ca1f0c43e87d926070bac1e15229a4521f0a435c86d10d54c063ad80aea5ff37446bc8db4a5fb4a0c94452fb9b6635e46e752f7826e373c7138d94a3970c1418b4eb584fa38ca620c7030e0a472c61d8c410b263ad264bc3bf0e0a325c97b91caa5f31c146038c97a5f20e341cc8c96a5f32fcc1c78ba8a45f48bc3e152f7872a2e4a97ac6d10b2a1c82979c30506294bc673a84d91d054ba6038870525d14bb60de83bca5d309ec13c8027017e491a972c1b304cd35e60dd8d78a5bb0c1c1cc8364a4b7035c92d52d989ce1a1a43dc87d10f648f296bcdcb0cba375a966c4f30d0d4b2e27380c49bc700fc6f152bd81aa))) (q (ReplayFast.packedGroup 6 0x1874057865d0eae351c6258865028a1fcc527843508924aca92ed2a5099602dc381870506c24b142b58c3b0cba37ec06880af0eaa21dc3bc87a124ba0532962d38125894de69f2842f09c64e6c73a8e9b1d3a0d8438d9378a7371c1c2f0939b1cf615ac9a1539b8e0615bc9cd93e91bda04342e0865d1a794fa6381870506c230fc61a85c11bf54f9605b86b30d56192427a93e127ca39d474d8e9d06c21c6c9bd53e5a7ca39ec75b836127cf19749c153e58ade4f8c6a3865d02194f8e61f8ebaa7c311d432a874500b94f261ee834523874d740964791a3861e429e0d2b123b14ede097935d803647628e1c0e305961adc355813323860d123c8c7c326ee4d746ec8dc501a21e44983535da60e1f0c93d937709e61e4496893a326ba37d406893bca7473a5c0688df0a6bb0d8438385e10ade4ee2968ce7701a237b293dd37724ee1c0c71c8dcb1c2e037c02993c91c86136493d935d0b4602bc9db80df1b961c1c720934523b20184958845f08c6176c8ed45a38e061d64427882d25a238e472184d91b9638cc381871b0ade4d142cf85a3136a16d42a191db1c7e118c959535d9c72390c26c8e1700a64ddc381935d015e4e8c9dbd1bd27c238ea9d1c0df1c721c1c720856f268a10bc271939b019a35cc01e805b08c6176c9d153459c861acc3558e370c924f349a2535d9c86136470b805301be38cc3ab875910ca213c3f9882d26ba4edc1fb93cd086a112402d93b3803604ba9aec4d90e3615bc2cf85b5274549ee71c93c91c86136470b805301be372c9bb92771bce4d7493d80af019249bc6b95367807a472293dc7030b661d64427882d0eaa21dc3bc8de71c86136406f8e171c66390438d856f0b3e4d9c2e0814b2766004c93d535d9bce38e472184d91c2e014c9bb86b30d564d7405780d11c764f0427284e3279a39043249344a6bb390c26c8e1700a6037c3ab88650fe64d7472093b709ca0fdc9e68e3b086a11242258e3500c7010c031535d8eaa21dc3bc935d1c654f2606f82cb27920314010812ea79338e43e18e3b099a385c029937724ee13cc27893c9015e4f860668d7327b700f456653c99c7238dc1fb8dcb1c8215bc26692770eaa21dc3fe8483093a128471a8d7300862b329bbd37705760ae470f5377a79238ca3c8c4f1254a13cc2659277015e1d5c3ac8865109e1e443e893db26ee4f82734ce610ade39a29f0c0b727bf0b2c17e53dd84d20044100814f1c4615bc7145377816e4ddc18e8d4d02594dde1df84f1254a4f7499893771b914f7627892a51c3e4dde165820126ee090a9edc75510ee1de47198e391b9639049aec56f26b91d964278764a7b3132c26a92591ce54f5e276938ea7ab16cc74d53d3878207629e7d3cf1b854d267268e2f0cba395a993d327269238ba9e8c06b25cd4f3e32e8db0a79b390c30e8e16a7971c0c384807100de01d46b584c5121e375a9e4c2bf1c2d4d3e18f934ea78f06b40d88dbd1af237726a3ce1f021a1c0c35986ab0c9239cc30e8d46a78b21743f187e107914ece38186b30d5610bc30e86491a921c6c9d9533ba5221fc2992d3252675256638189589c6338c472b53c3893614629dfc49f09054dfe9bf8e42a7374e6c9df93c127864f1461f9342a78b39dc2718e72987f1c0c38283610e3630fa9e1d3bf1d4e138c74a53c19c76138c71b53bf89ce13c474653bd89e6139c75053438e061c147478e411d6e480c1b093431d35243e250890e96532ca40ef53bb87ee121a9dcc7030e0a30fc61a859518614ede72084ef1c6d4ed60d481ab1cf54ea60868e1f0e061acc355842f27514ece7508e412763039c9d653af90ee1ff29d6c073058a031224ac07509294eae70b8e831ae14ea6324861d1a9219cc6a353a78fe21fcc43b88650ffa1d5c24180af09420ae49d2cd7b1d0638ca9d1c0b70d6e1aac09981f707ba0d129aec12f0352030c05e80690e0a009c07480f104fa053c0a5836126b94a3e057928f02454e8606c9398a73f1c0c24cc07509314ad638292b50cee314260ec70900ee12842628705183e308433d8c1ca73b19745c9539b89ca13bc7465399858e03129c0ce971d4e19749c053979c863a0c6c15381885e1acc35587052702389292cc2d524b14e562d984ef09e63a529aac77900d2004c9aa5393816e030c17c539189e64e3e16a8686a71b13cc983537fa6fe38ea9c5c0c30b654e2615a82bf1c314e1e381938589e616ca9c1ce291d6e1acc35587051d1e4e0632493098c3a312a741c2c5261104360868e82a6ff1a34717537d816e0bf29bdce9d0d661aac3828649259231329bcce970e0e1c142f08df10b8231129bbc61b0d094dd61418a82a6e713b434353718e0a01cc168827d00561c0c2768498a6df139c9b6c2d10d0d4da66e193691d054dae6db8e371ce64da60778361029d49ee3ac884f105a1d5443b87fd1c6638dc93d8de71c82390c241871b0936167c2da85c10b7e38ec71f845b0a2d49766fd8e8324ba0d8413f814f002209a29b3c7031c66379c7208e430e36167c0e789b48ebb1d7405753659b7a15bc6dc52579d6e15bc92b536390ca1cca92bc70324ad4d863818e731cf6480c2b78e74a6bf49ec2b78e40a6bb379c0b78d8ea6b702cc05f82f8a6b336f46cf8d8101de05d40a452d7a5ae3782243c65d090d290e381871b0ade290a99fd33f1cf6) (q (ReplayFast.packedGroup 6 0x1e449f088db1c55234e35586b30c924f8475d476b930a051c0609307016602fc05c870511a625646b441c78d56051c06093070d66192435b81c71c463a74964876b11ab0d346dc831f26662fb23b5ce970e0e06d40e18df10bc23a6c2e0871b1aa1071e0a380c1260e4d1c35586b30c92067438186b70e0a26141a681c703721dac03b8e8311aa1e4446d93ab06c24d5a46dc31f11b60d846d847918e0a1e441b0939c91ab1aac3598649255e01a438187090e0a38b46e18ea71d2a37ec98b831f01de03445c98b8b17224b9c23e8431170a3aec5c1846f09811dae35586b30c924abc952870b0e1213140cb876b11aa38946b88de5094230740b889ef0732289a46ac709098a2f945dd8bb68ed71c147168dc31d4e360c66d831f09420d845c241c78d6e1aac4c2834d028e030498386b30c924a9403480bf01721c2438288d3038e35a49448e8304f209f4262876b04fe07ec07788d511c62ee42b78be5266e4c924c2c14701824c1c05f80b90e0a06d40e18c51130a35a69a28e4099b701a47539397265637ec25080cd00664aea61cc46500b930c607384e301892f9638484c5063e36ec6b48db70942307430e839919c92ee67418261176e2eec9d58bb91c492ede3818bb717c12eee30e8e8d1afa2ee62508bbb0cf62ef25dbcbed08fa2ee246ac0691b863a9c9cb932b1d2a03bc46a41478e0a051c03982c5130b261413e49fb81ce27ae27280c4930b037c52a495994aa09f2471cea11d1e38446c088d587ee00cc25080cd00fe005c3e1d3630e951dae38484c50e061c149b28dbb1ad2128460c8cdb07322eda2b4d2b900fd051e35986ab0e0a15a43b592c503524ed473a8e1f1c66043495f865d0c9239cc6a3861d028e312a3b5c76b1ba24e349e3476ba71a4ed22b4c7030ad21dac96287c311aa238c73a810d01be197472c898513d616cc217870326c2256422f805d007e00f49588d87148127ae2779378930b037c1ee938303dd238e35b86ab069a1c0c382836111c6388c6dc8e9d063e2e5c38d92431d35238e1b0842f0d6e1aac1a687030e0a238c4c289eb18764f3c32e831f1c5927ae21788e30e0616cc48749858d6e1aac1a6842f09de4de44879343264a30fc1ee8e6e921f15bc9b2831f1c51238e1b087030e0a2e2c5c9856f0cba4e5475b48d58f861dac96286ab0d661c1432488d51cea387c739810d01be187432e939b1a8d2356355876b0d6619243e192c50d6e15a41a6870506c223547118db91d3a4b2418f8b9091ab1f0c3b592c50d6e1aac2b4834d26ee49dc469929909ca235246bc9eb072a27ea46ac3610e061c1446b88e311aa2e2a471c6ab0d66192438288db1c5a197464b8e1d07ba301a46dc705063e36dc6e193cf2611235e1b087030e0a15ac61d8b8b0cba38b49528201063e36dc6d58dbb1b864f3c30e80d12681235605b87090e0a2e4c32e847d170a13142608ebb007a471a469c3610d6e1aac1a68c5111ae15bc9f38eb68f871dac96286b70d5615a41a687031c6638e470b8db11c860c7c3c8842f24861f0a468c03d00b91f0e3818e4126be1c6c5f247918e061acc3558e370c924f342b58be08ed71adc3558569069a1c2416587c30ed6059c6e88dd71b9236a46ec80df063e1e4427880c500de234c9e547919b9236a418f8703271a37546ee85330ace2f3a3b5c5690f221dac21784f1257e1f0c16586b70d560d34381870901be031403784c511a239d49b08e77121e35ea468c7030e0a0d8446888e311d6236c9b2847d063e388a3b5c7c305961adc355834d26ee49dc38192a5260e4e34265876b1cea387c7398e7b1b6a39dc1fb85330ade2f3c72c824108724e9c8e292d08ed74e3498387c30e0a0d843b588d726ca23547118e8b1d360c7c2998b8891af1c0c3829325171630c41ee8985023e36ca46ac7090e0a4d942b78e291d1e0c7c5c98b8908fa14bc5c28ea9098a130401e91d68ed7132c95287070bc223549b2876b01de388c7458e9b27464d3a46ac7030e0a2e2c9dc8e29063e36f23b5c4cb0e0a15bc9b28e291bea4ef4077831f01a22e3405787550eae21dc43287790ed605240e781208f231f0c16586b70d560d3438187091c6638e470b8db101be0c7c3c884f1018a01bc46b88d511a7131423e88d28f2336c4381938d1c6e3904299856f179d15a69db927b0f224b1461c9355257e10bc06f87030ad239d46f69361021a19744ac845f25664d9c52081711af5256673d8ded0e061c1c2f08e770b8234f22b4d2bf085e4b1492b93a90ad225629d4c3610e061c149ab525786c24afc21780df0e061c146fd925725ae117c9599367140205c46c152d79d6e1c1c96b5355a6aa4ea49e4d3c123c94ea635b86ab27914d5635586b30c92037c38293551cea387c739810d2752187432e939b989605145279383a56201629aac70306c24d5474e937b0e364f529aac7030b6631461b0870526aa1974628871b27054d5635586b30c92037c3838eb70ade4f8c9f092d78bc24fa475352c5a5ae059a61cd3b71871497632e92b4987349ec3c884cb016e4ddc93b87030d661aac3829379257e1394952864924ba39d47118e8b27463a741b0861d015e30e43aa875710ee21949aa87f3086a1124030525d8d561e44359927724f64de495f8649254a13942c784cb016e4ddc382925d1c3e39cc968810d07ee) (ReplayFast.packedGroup 6 0x19cc6054269828e053413488db120226143818a430b6638b427292ee94871c0c5218a878b6601cc38280c309ca09e414c8a798d1a095c7064a438e06290c2d9405b8b6a035401e81dd02da0254286805a948701cc38280c304f20a644f7c2571c2924060a3814d27b624024d6c71b190d2406383870b07d6065c4ac80b514860f044f789ad00a6240438d8e2894871c2c0cb8dfb1bea290c94f8d8693df1c0c1e089ad09b2243c6c089b582e215ac50849ad8e063adc6c1856f02e2284246dc7070e160fac9c481a900d21c0c70c8de91c62395c029890f1ca6261401e80d50b66014c27284ef1c9e392c46d83f70c3a1d5c43287f300ba112421a49858e064e2c4acc0730e161c24382928b04f1243e9c481a900d21c0c2b7871b190e26d40eb81d50b3e02bc4d6882c84d3051c0a69389035201a416c890f1726256403780d5018a139427792a513de0d844c28ab90eaa21dc3bc87a104d200442b5814e84d3035401e806f0e1209a4136827f0cba025c26091c71d7527be9558e4292b3051c0a687070e160fac487819712b20d8438482a90ad62eda4c2d3811d1925669c487031c2e379c6b98053078205c45dd85811421243e381870526924a8c9a8414d8e121c2c0a3814d00e60b44382827904fa082c97582ac91ab095c705414da65e05323e6c1470f9a1d6c5f689588f9b1c2c38482a90d6e1aac1a687031c5e385c7208db10ade0c7c46a8a788eb3117c02e414d828e4e240d48069029a388c71c805304020d843ac8a4f09f338e4726870b0e061c2438282a91afe0a0c0658a8b04d22a443d088770eaa02bc2cc8e9b237a3a5c26284cf150e3a2c27c84ab150a116474247599c720d84726870b0e061c1c1f58df107824e1423fc7030e0a2ffc60593391d3505360a38703029a2f948de875917da293c3ad42e9807a2fb41b080e50e0646f49c481a900d215bc7148053130a21dc3aa87cd08fe02bc48782e906c203943828c0708fa2fe4967805a921f1c0c8de938903520efc998831d0266243a23fc70508fe30aa4c2c0690ef21e844c293dc8eb70d840a39389035201a438587030e121c1415489ef0506032c54588a7151a15bc23f8e29015e08043ad4bed86c21c0c8de87051ca615bc61247598e0646f49c481a91c5e385c720805309ae15bc5278703237a390407280691ae6032c0578759109e20b49e081f10b6a17542ce8e3f0a5a14ac6d88e37025e00a48db4be5829a139c38185b317252eee0d480690e0638bc6b98de702e2032c1e081dd142e28443c5847f24752ee63ac80ae97271c1c385814707d64f6c5c1c70b0e121c14154819717060d845c98bb70ade37d49ba8d80976f1c0c3828bff15160f041418d6c97271c0c3828de91aea394c0b8856f14012e0e3818e2f1ae6379c7208171078215bc508414d828e053470b83611706293c70c8e171c4a1c2c3848705055213146b884a105062a1a5c1c14d1c2e0d840a38e190e161c0c383870507d637941e08bff0ade4e14714414d828e05349c38a50957313349714a5192b2293e01e91d8930b09fc95b925b02da367c076814892b31c2c38187090e0a0aa4262895906c227bc4c28e4f1d420a0c2b78a8a93df1c2c38482a90e061c146ba8d810ade235454549858e061c142508a8718320a0c2b78e5292b31c2c38482a90e0638bc6b98e411c7615bc2508ab911ab1cd40e3c04123b105360a393890e161c0c38383eb038e4e1406a8053035201a43b583610402238c3aa88770ef21e84134827f256e23540b6814d029203bc9b248e391b6393c6f98ea1019e4c7a46dc4cd015e034c0688de891ab035438592b7032a1f0e078812e8ed71c1c2f087031c5e379c7208e3b078215bc2e08c7c838f1c1c385814707d61c0c38484c5032e4e14385870905521c0c38387050bc2071c1b0876b0ade280460c8c3517fe2a2c03c81d31ad9071e38385e11c5e35cc6f38e411c7612841e085c118c5051e35b86ab0e0a051c05c80bf033a071c6e88dd71b9201b402982bf265e4b146f092891d0609e413e84d91b8e35ac13f801d00661f0c2b480cd0192376499e8dc50e3606d48f4834d1b52376c18f852d17b51f0e25284a11ba646e46ec47918cba4c720e3c1470f221f0c0e348d38ade30fc96b47c3818202cc35986ab00b2018400f84650c82111a3c8d32f028d1dae3828d811bea3a840b884a113f9071e0348147033a03049529307255e4d1c0e38e751c3e04347398eb507ee18743b58db501de1e4432e8e33274a4a247018033002e1cbc43b87550fe202bc95080c9267d1e463558e1f01824c1c0868e730c3a1acc324870b0e0a351c625856f028a39ec52781b9113e06523b5ce1f01824c1c0868e730c3a1aac35986490e161c0c08d81b5269a37b42b78d470cba38cc9d28e8302e2065c51f41c78d56051c06093070d66192435b81c71c463a7496488d501824c1c74e92c90d561acc324870b0e0606d40e18e9b0e364dec6a48361028a38e45288e83032d071e0e3814701824c1c35586b30c924a9403480b3017e02e438586b70e0a26141a6876b0372234c3c8826125123a0c13c827d032e09fc0fd88db11c638846d78de5275637f41fb80ef02e200cc06480170f8601ea471c31f27c2370246dc8db27c238aa46dc8db27c24b6a46dc7030e0a2e445f0814513ed1e4635586b30c92)))) (q (q (ReplayFast.packedGroup 6 0x1d1635186b30d561c1c1ab82510c9e1be4231863e8b530d840d493590ade30fc9b445a3836a0ccc09644f9828a016c06e8707029a1c2c1f380590e8a00f401f801d00c211243848d37038e0a941df84df06c24c9c0d4927705aa1e44127824d114e186c18e8333259a4cc43e787d30fa22194417884f0fe61dfc3d193590b46382c0ff84f88b4706a424084d70ade10d49b544df80b6051469b814d01ba38e4717870b0e12071c02c82a5007e00f495880431b1e35cc39a8e3508ff131c0ba84a51395053602d8145021b34dc385870901c6071c0a6810c82e7168c730410d81c60b1c17c40af836a031202dc1451a6e49dc385870902e6016c73a8e491c6602bc086865d08fe038426f805d007e010401e92b1054a1cd46c389d689bf11d473f447f80b639d40a28d3724ee05cc3ad80af85aa4b649ec8ded033e39240678d37264e1e447398055015e1d5443b87fd07ee39dc9c784f31cf615bc9df405b8e0e1c2c0b983eb028a34dc382805b1c9a37c471c83c106c2302c603847f272219cc74e405b82e605143ab876b01c2016c1b087790eb205140b987070e160fac3ab876b00b60d843bc88d100de0d843bc80e11a6e1c2c35187030d661c248dc805d08ea11cc30884df11aa0a9404b850d0b512356104823489bf1c1c1b084df0bbe31049a4865d078237ea468c70b1a6e1c24154836101c21a8c35986ab2372017423a863f0c221d4c92e870b0e120aa43828e571bf61cd45414753841208ca02dc0e10e0e1c2c1f58d37264e38bc7218de70782016c22f88d11bce1c2c3818197136a35ca02dcd371c5e379c1e088d51c82033c26c81a924ee1c0c71b8055015e1d4c43a878511c601bc02d85a891c738bc6f3805507822354720870b0e06065c6c58bba91ab1c0c2b789ac91a7133426c8ea68ed705140b987070e160fac69b875726fe0d843bc876b00b21c0c3d0c0b3016e16ca3b5c76b11a60d847298df50782137a3abc14505aa4b643ab47798e061c24382803f007a4ac40218d87098e2804502847d13f91d5e0a2879105aa05cc383870b07d606a469b932724ee4e3c05b84f317061dac46a803d11c61d543ab887710ca1de43d087f309021a1469b879111aa186c31688e508920172472c8e5086a3a4a472c4d5099a3a32453c70500aa239c45382251c11236e021805882e705cc0a248d58e0e178438280551c6e3a3c7468def06c21704472479189e249620b9c70b028e037c1638d370e120be40a6d26f0555051e0209206828b05340a281471b9237340e382571b8d05360a28dc9028e37340a681730f2237849428dcc8f9b01cc8d3414d828e05146e887070e160fac6e48dcd1b8a0f040a6879181c2095c6e38e5f1bbd05366ee8dc51bae059c38187070e1237642f085c118fa11f463193db098905160a38145029a387c72481c704ae380a0a6c145028e39d40348ded033e05349788e7f1c9237b40678e1f00a60acc057875510ee1e84086875b01c211d43e6805d1c6600643c847cd8566080432e826b05020a0c7018ad91af51e46070870b0e121c1423a8e5f00ba007401e82ad04f51d6e0868e490d1a39da0a6ce1f02e6053216cc2d10d1509a6020805c82e713cc9969298829b1c1c38583eb1cf615bc0a6936f1c920bac71980e10e161c0c384870517fe320c1328a9b054a397c73f414d9bda067c0348e49019e014c1598e7b09ae02bc3a98875104615bc73b85c102e6127c2c64145828e05340a282d904d1168e38283610f210b6646d88d50e0646f416c92ef0e0646f40e38a7885b30b640dc86b30d561c149a492a301ba23ac06292b505d313bc3244269828a05340a382691d3a3a6c38d88db038e243a134c14511b6051c0a6814504d21f3446a87030d6e1aac38285a31c8229441b0865d0eb6137c61d8c9712020ba22d1c147029a05143e688d50d6e1aac2b78c3f264a385c2d18901836a0d32134c8db04d123564808e568f9b05140a387cd1c4639340e388d4921f382c726870b0e121c1471c82a506c24d4a3e6c14511b61f32480c1c7121d236e039870501ba071c02c801d007a373c13d47cd828e05140a6826911b61f342d18e171c5229443ad82e9187d1f360a3870b028a1c2405981b503c21f340e382a5256d168e0a3814d028a09a446d84d90b46035c037814d028e0b643818705018a24041b0865d14a20ba461d49019ad2138c52845a380a6051c0a28269029a4e240d480690f9a1d6c6b98d690196037452884e30b4602ba46dc70b0e061c243828e43262e3adc0e3856f054a38541408a8a84d338bc5f68a50828b05340a393890e161adc355870707d609a446d8e231c9a3a746f880530782033c0a28e9b03860d346dc92f9063e19cc5d648db84d2051c46d81c31201243e4f78e2c92031adc355834d0e0e1c2c1f5856b2649236e383870b028e0fac0a68b93120238646f48e311cae394c029890e89bf1c0c3828bff180e15bc32e8eb684d31c1c385814707d605349c481a90e0609a47118e4d1d3a37c402983c1019e236c0a28e9b150e39346f880cf00d21c2c3818d7f032e25640b880c31436285c2d7867f0b6a26ca0a2cdf11d3a06a4034870b0e061c1426f871b015e321c6058753028a21d450d87852562065c0ee80d50b8216fc74b91e71d31236e7268df107823a74383870b07d61c1471c8361180e) (q (ReplayFast.packedGroup 6 0x37d600d822e9be70fe422a843e983b076460e807a9be3012404a4def892a12641fd84c89bdb012c11a4c9781ca325a6f4c7490fe1379e0dc80e513d53796028853310b647dc0944ddf806201440648ddd0b461d9c3a34ddd82f601ea6edc2b507820e826ecc6c30469374e15a83c126020fb41d04dd1807a02526e7c1bb01f2058a6e6c66b098d371e05b80b50d0d371603d8c1d03b5370e06f8dbd8086471a398c2b904021cc26ddc0cd006a12ac03f4db982c649f408085789b6f0be406185189b6b011408a4db388e601826d7c0b305f136ae0e0812e9b53039c17c4d9f8aca16aa31cc4e50b6118ce31986390d7d366699081ee880b101420186be9b2f0b241e68d829b1f0ffc21343db87c60f6c38c4d8b89ca11cc28e4d87a3b206d49d94d858592038c1e882f49b07039c17e4d8189a21fea6bec1c1018935ee025811710950f5e1eb87189aeb0c740994d71838604d26b7cd4d1add35b60e082c9079a0cbc1d94c6387720eec1c18c629ad70b2c17a4d6985960be26a4c0bf03dd351e073851899b70b2445b4c978ba207d2643c36103520522631c309240131461d480c493f70b240e289fa989707146034c418b92141261fc3f308651ff60e087fc986b076c03e8c1d8e921e1a19fc33f06721afa605c4ef088d301e16b91e297db13bc2224be58ec61d2a5ddc3f909de10fa5dbc02702292eb61828362972712ac03e4b8381c247525b0c0e100b12c5e271843e96130c5491b87db07852b662e481da93fb18344fe4acd824647d400b4ab98fce126c2094a918a6604a2543c7fb25012a0e905822e94f30d741d94a51a3e208da521c69f0f65285e0208058854f0fcc21a42a3854e1c5c15149fd87f2115c21449ef900e14124e5c191012526d620e8667242618424d9c1c10265045e0138116935b036c25d8096930b0fe4214473180f61cc4135490f8fc20f121ffc3ff07fa1afa44fc2d7077521f63df87b290f303c444f812e86971bdc32c434386861ac41a547958f2a10d243bc7a326460e822b4c0670ad121d606492ba90db01ac94148658b1e4ca2243c06d090d218e03693ba90bf0154938485b89ae4a82428c6c123d5213e38292088b4706842d1484b809608ba422c6c123a50526034814880ff019c03f408380ce020a135c06b04d5052e034814a829f01a40a7443580aa10d203dc06700f51216036848488670154219443980aa10e221bc055086d090e029824282530144094412380a2048a092c0510249049e028812682430144090448380da120a03ec06700f90206033808084db01ac136484390da218a420c86d1081205643688148f8321b43e0479b90da1e6a3b9c86d0ee520de43688368f5721e43d5473390ca1cca40dc86510351d8e43287628ff721d49a547e390ea1fea3f0c7e30fc11f2e3f187ca8f7b1f8c3de47b18fc61ec23cfc7e30f3d1e0e3f18782907b216c425483990b6210a418c85b10711a7e43e869e905f21f442247d790fa20f239bc7d70e6d20b63eb8830903b1f5c40e480f8fae203a3f6c7d70fd9209641788509047213c416478b909e1e2a397c8770e5d1f9e43b87e68d3f217c34f458d9046163239bc8250b19005e39b80168e671ccc00b472f8e5e005a480c36103520aec1d047d1833e1f42475c073241d239e03992108e031b0438048e58d82477214bc073052d238e07091b491a703948e7449180ea124204dc06f0135025e03780968c271b0c309449380ea124a24bc075092d09f6039827c84eb01cc13a427780e609da13cc07304f1234603991a484f701cc13d43778e0a0dda37cc6c10df115ee381857a8afb1c0c2be457f8e0615fa2bcc7030af102560378094812701bc049409980de0262308c6c30c21186636186188c2b1b0c30a46178d86185a37dc6c10df51bfe36086fe8dfb1b0437e437d8e0a0df21bcc70506f10dd6382837482cb01c40b2416380e2058a0b4c07102d105ce0398172915f10048f748a780824722402c0e11cbd200e02191d68ffb0b5c96547f38cce1c623e9c1b5115d1f4603480ed02de05223e7c72b0e311ebe3dc879190b61eba3bcc72d162d04b60da812c8eef19ac152476b836a470a3adc729070a467a3acc66b09811d5e2ea81f2831f063c02281188eab06e42e681f08e8b17340f94735a5261f3a351c5cd0b5306e42d843ed905e1f4a1f2c3ed0e220f920b5c7d7100905363a3814590ea1dda02dc05b00e21c0c382814503664d740b5414580b62c240a6870b00b22b3405981448b4703ac09b812089f30aac06c82fc89bf009c6d39246890302cc02c447f80e206fc4fd41738e0a36120a6c03f00e21c2c381870516c105160cd927e821b089c8d1405b828a34dc02d92c505aa1a143168dde80b705340a2805b021a392406e8d371c6639d43858709038e016470182a5007e00f495880430502365c6bd847f1ce1053626f805b028a1adc355814d09024f241a384f902e639ba27cc2d50d6e1aac1a39325259a39a2240c0dd0d461aac383806100b24ac40f981ef06b615640dc86f908ea176a0a6c05b01ba137c1b081451a6e053499381a924ee1c2c38387090e0a0efc1f381c700c20164152801d003600fc01e92b109f2168c3a2831d26621f4c3e8882f109e1dfc40187a3090239346cc8d7f0e6a05d44e3448183521c0c2d48481237a234c2b5848726d1) (ReplayFast.packedGroup 6 0x18ac9aa48eb842223aa4e1c0dd0ed916be27585750b5d1a1634289c3044e274a342c223044a2792341c68301861a129fac6770e3e22043e0884106421a6c31053f3858e093a3f3c451095600d426783f327e64d743f887e708214fce22884ab006a03342a18e31882238c428253f18a861524686473d80d2015429581ab0e7a4d7208ec3f3099e12ac01a8dbb0ad21d2c08e92a7086507c60f891ff03dd4fbe06f876ca7db018402f80b727d7007c21f53a5a74a1b9a03dc17b00f54fa60c38094a7cf48d438e4c35806230d29f2c17d03b54f8e2e58d9e86d715d40b2429786d60a5a9f0c22f0c2d4f7692a87a524dd30760648c1ca7b314a435f4f0182f605bc78053d5835e4f3e2998122a79b12c4213407b850e01ea0c8c1910e314f2e0bd80c900f94f263b1877a986b05ec61a4be5806203245f253c7850e01fa9e0c5ef0c214efe43786eaa77b1674416877087bf1f841e143d787be0f5a9ddc6770c3d4ee633b839524ad4ede1c18164a76b4adc30153ab90f6099a9d4c13b0342077a969d2d3256108160ad830906ed080e10282030d3d4e9e37293a58d3e219a9d1c7f5254e47d4956800b02454e762f78612a06f196c32c85ef0c2d21d603488748c8f48dc18d46438c8e1ab43215033834240ca5f2c17b17c93c369ce903702ea3c329cec17b02de3bf234ec69d0d3214da9cdc6c70e394e5e335809109914e561fb8482a71b1ed443449bd937a1baa5f2c07d17ca042a9b5c38326d54b6e36e834f25b52c261818b08a71748dc9c4c7db270f0bac1e45383844e4e06747937fa56e0c529bdc2430ec204a28a8c1f7070e07c289bd1370c3a4542711c7051c454de633b871ca6ef0e54915937587864dbe3f088849d330e2474c536b82b606529b4c5ef0c894a2638a9288a6cf00741264ddb8346376a9b2c27d04ee4d8e184936187020dda9afc1bb025d4d761f9844d08654d6601e9248a4cb010c9325357899a127424184110fd21ffa9aac4f108811a2e05b80b50d154d4e25b935187f612429a7c093269b0e0c38c534b8ade053a9a4c1a701de04a29a3c4090d7d4d1615c8242a6870e240cb819b01e649129a0c4ed0812124a99fc14308f615f299ec82f0f654ce6097834c8cff0dfc33f5337969e28bc083899e9f3b3e747d0852f1ee54cce382837f0e3147fe39491fea66300fc02f532d8bd217f291cd32d106217fc34b869b0dce48e418c532d8f7221bc18c932b8d321b9a994c1b723914c9e42a8694a64b1c5c0cb8195008a025a96bc5ef25ad4c863098611009e39ca98fc673085b17a4216865ea63b17a4419882f0cbd4c5e33885eb0cbd4c261c4866b01220aa2983c419084200b297cc39507894bc6024809aa5df0f9c16d8690a5db42ec862865d219d4bae41b8856a5c71b6c96dc7270df54b668788f4b0506441a96bc64d0c213c9e1438f26a5ab13f434752d180ea01c42be52cf8a1a178a966d1950e3d3dfe7c48f7f02e23b2a964c7bd10e61ba2962c385257f1b0c3348718a5771b348d152b98bfe4ade41887b8a56b0c0c0838316a567197434852b186060c5a950c38700de01c495052af84464aae18192d4a54b0e648cc52a38bd217fa950c1eb032d4a660378021003201c494ac11503314a3e36c9222a5170064011822e8c4b189435f52899bb20aaa3e4c83d0f914a1605d80b105f94a0e00c80230469487e90f8880a5031474262527f9086220293dc0bb01620be2787c1751e1d49de1668211049d49c60248096842f085c10c86bea4df01ac1589300a4bb0824127525b8c3a10da92cc0d90526025a92bc6cf0e3d12d625a8718a48706e4062523b89c614628c8c3c50fb61f7491b886b232121ee43d8866a427180c908d1a10dcd18062f48600a41f4724062807124014826250849d1d9d47be34891eb8e8221ba8f3c3510df9478e250807ca3bb15bc2414ee78c3a3b9a8ebc65d090947563be874d00f9474e0d380ef0291473e01c810aa39301cc16780c4a38f0b4c12651c381d603bc75f51bd81fe491225fc3f9009212fc04b8669085546e6028928ea36b013c01651a78bea469636f86bea33f185c333866901353aee15881ff050209aa75bc0c3016e093c00e805c9d6b06ec07c81349d0713a47414ea983424a540934ea78cc23a861c5826106e93a761dc836f18c50bfe06c809685ef0bfc05a82f69d37486c3ee467f874a0c241ba45998b3219fc38e4e998122066a74bc2c907793a4e74983ee9d2b19dc3484e9393f6178a747c5e70bfd3a363eb883282331c9c38c41138232006c0894e8b8ce61c7a742c2cf07753a0e2008440885b17f441b8848884b109400f842c9cf721343d8918c9cef036c04b4e75809212dc739c3fb084d39c60e485de9cd3165c2b84e61871e0d9a72fc0911caf056c0cc4e538e52176a727c58f0e390c8e18183950645393635c86130c22013c1fe84269c9720bc3d44e498f8e486c8e54e438ce6198a71fc1eb07d138ee1c583769c6f056c2bd4e358be600b2719c6c70dd138c63f388089c5f1b0c3f94e2d85d61a52715c5f30be200b2714c2e505153896036806b0cc5388e1c087189c430e6c1e24e1f83d2078c0624e1985ce0a2a70bc38b0789385618283689c23082c13b4e0d80da01ac7044e0b90d62122704c5e90cc9380e167837125d937f603684d90ff537ee03780d70189))) (q (ReplayFast.packedGroup 6 0x7343db554f8dbe17dc35f554d91d60dd2aa4c6b90d5e5522aa5d20106ee0b3c13b4cdd99ba160c69d554984921922aa3d2b90635551618483af06e938861ca91931c42219c2dd91952455550e67f85831991550633d943924da495aa9fcd050b06333aa9ec6c10e0a0c2436e86bea8832b2c5608aab158a510455e5469a8d209daa9dcbc10b022f0aa9ccabf0b022b02a9bc223051154d62918abcaa6754cc2c08585145954ce67d858914551cfe39f86e6aa630c241be552f845254b61ca8b08a423484499654ff85b653faa95c52319ed54a6a1c926d2a45549e358824d0c9151a62f99468a69b1c149a65525809e10a2a91c67b0d9e1c729d3c303274d548611291a2aa3f007c02c551d8d421a9431f533da67a0c5294bc0df252d546e12b8ec4aa33098433f5517861219fc1d286dd069e23ac1a24d33803a34caa8ac3b12391544e36e834f068954463eb8866aa1f20e430f4e178392385aa3dc3770dd20e2ca3d88669c6b186430984231c695436a1d8bc8aa174adc18d54e5a6ea529a994c38329ca122c0ad94330af61ae435e884f06ee185c25b8423032e021c99455098d76213aa83c7dd0ee60502a82c55d0df1534611494d123254e36114929586064e343744087810e4a52a81ce9b06355406475941aa9ff07241e454fd9d421c7aa7dc6c90dcd53e6114943b86060c52a19c38328654d1e2039346a87317ac33d865ea85f50e4a1d942f0706056c94a54f789da0312a7ac37f06120e941bb5439804e00a4a1c54f3a9e6288c2c38a2ca9e716242c58cc4a9e3011c04a54ef946a162c66654ed98be162c50654e78606539aa75c4e10bb51ede1ca87b68bf310242fc54e989ee176aa73c21d0629539629381610af5538e1138e8ea9c3138424954df8e0a0c248d354dd880213a424954dba2c6457c2259158a9b3010c23c54d781860eeaa6ad23d121f243c44254d397820e5468254d186064e32a67c06700d23c1c77e948500d2019c49492770c3a3bc2a66c6db0c9126de0e981cd136d532ea3f86e8a993126427084c8a89b513450954c781820eeaa62c0290931530e1c28118a983212441b932c9c430e5471054bfa06e1862a5ec2c504f952ee013802904fa030c24c549d817e0304a4e54b982863852a5bc029003e0452a5ac58118d552ce20e9396a963143c06254af8d821c9438c54ad85b60f22a55c54119e152a64178852a94f1b4c1ca871ea94b04140a18198a947054c0cb54a189ee1a3a9d2c5eb0d924e92a4fd2251759086610c820b0c25527613e802b0931526e9bc9457a8ae2202a4cd2270e3d525e20e92d6a92b06ec07c8164a927039428e5491a71a1baa3dbc7b72561521632585ef29094f0632593c0a91f211ca46c8550d1d1406280868ea6f31b3c9bc548b8bd25062a44ce8f0d22521e12b8620a90b1b6c31f54838cee3462a40c5930b2a33b25c0cb81079151fe3238868a8fb165c9bb547ba32a4bd2a3cce9b079151de00f8234a8eb1a8438c547385e60ab208cc6c1023151c605f81f6a8df385491292f2a8db19c468e487b90f61ba2a35c67327cd51a61058616a8cf1924320864f087d519628685590bb5518e20e86168b5b19cc2d65461809e1322a2fc41f0991517691a92f4a8b720f4441871e9c4338848c95459884608b430b4fc39f723f1c38d8fc2a8af21ac13354478da60e54a2354558cee495aa29c1b30189514621184c89d530144754544f858a0bf2a26c1cf1315382e7058e42a893140434a447188e25122a25c211059a09f2a24c45b0c85511e12093f4a2f319c48bc54458a822662a21c20b0469510633d9178a87f38cc8c98b0aa69f1c149a74dc58192371239ec4db0e7901ee067807a986b032461a52898e264a229ddc6cf277550ae06e8060a6af0fd49ab4de5835e3792603c06f180d4f1e01993c6a52f0b1c94b534b83564d2a92dc4dd24b52e4e0668b929bbb00c46ee4e698a4639a272fc3831cbd21b615d886c890f1364243486389aa218a42fc2bd10bd216e02a885aa7ef13349fb45af837e16ba9e5c1bf06d54dc601893caa38b0b2c8e24de181f24d7a6ebc395245537560e2889e992f06e464b4dcb81be35ba2d1c0510b4530e606f8c38908b1c944224dc980d21c0c0368dd7240637540358dcb1a6e37249b88de10d661aaca1541698e061c140b4802924fa030424c81bd00b50a5e167829691a30b34468543d89720a7ca17d42f2876025a916d20b245950ee00e801f287309dca1bc0c3092550d60ad857ca867056c2bd86bd240150c6034806b1c2950be05a80b704ee00ac249542d89e60b44062542b8c3a1924494542989de37caa13c37107d55096114828ca84722d43348944a843390c4a3541f83d61782a0ec5591211506e1848344a833089c2ff54178da21c72a0ac84d0f620a2aa09c2251d1d50461638252a81f089412dc25b1d1e503641a8798a817009c00d82349397035c4e5540984120942a03c69523d61baa702c0411c094d1606d809885b313b416c503984024d12787d13f22a619748784f019e023c3c81c54058daa1b2c3688d60a807266c2c2894c996f19dc3398cb6a8031b7c2f7863ea7ff180c9fed2eb0d21301e06a8c06a49300f423a9248a7f711cc9ac4dd181aa37420fcc03f03f14fe62fb802ca7cf1b1c9f353f787ea12742415355877a0eec1bf920093a7) (q (ReplayFast.packedGroup 6 0x55c72695df0e1e1becab18529065a10143224e4d8bde54f436d8e4d0e1e5412ae4c8eb2b4b0cb41ba517987060c2459885ef0cce56ec308841b2b49234e1c188d322f2056cab295c92aee510674286bd2653164c2bf51798b32234eaea86e10ca21ed41c186672502576c0ad93292b5e55dc4698a830c2e106cacc91791d09234e046945111a6065a742d2011d0a0dda8bcc38302b655dc2c795af2aea1bcc333864b0d061944184953d24020ddc2b9826107162fb42d884e5098a01dca208cf91a3a45e46585441a88219cc391887f0f56088c14655db8dc255d437a95d50c961ed434195daabd319ccaf3c2eb0d2157961738690abb70bdc2c0953918d234141738673221157563da95d50b0e332aae4c38302b656bc37083092a7a552c293801d022a5722acbc01d004e565aaeac6e10c9655d437a868305ee31c45638d211a320b9c33b9108ab83108430a55ab8d7a56a6293954b003a565aac7c74f0c291ed63da8d0e924317aca94884308f6563a3dac6e112421c9caba8d0b2a2e1664ab2858f178656ac18187b52365563e290857e994f1f5c42949219a1e56a4aed8d0b194e248288ac3090dba552c015958e92431664ab283832aee166449091152baa4c86ae981f6a22b56bcae09320994f1b84328864b0d0619cc28a82f71582331465382e509fa4452a84c6711aa1482e33383832a1210742119281241556a668583832bb624845608c6b1a1e0b9c33995a92652163caf2830926ee2f0aaf2c6732bc73a9c34855a98dc20e0cadd920b0c9656a417b8a83212f1a0c84b55db8dc2056caed95e18e4e55d42cc55dfa782106429455dd8d064462aedc38302b62b046858c6b1a1e0b9c339869110a64654a53953b0612576c753c85510a6211c8ca871d0e461a5c75355db8612342c1c18d0f0ce6056c67d85670d22576642a8853108e46547218ea12add57561c19577264a574e05b85b08dd3161c59e46e18dc21ba4ae7d5d51a1946ce33986d30e391ba6ae786e92aca163c37095d302b653d42c38ccb199e2ed4ac6888110d646cc4ca55d3ab9e342cab28d0f0b1e515e339939ba8ae4e6a374c6e92ba61b84aea55d787764872aeac5871999574e3748d0c9c7713ac24946e9ab9e1b84ab2858f1c76161c6658ab7199e317c363867305ce4e6c440888310d61d0437485c30d2538ee0ad83831a1e2b046858c6b0ce60b9c9cd9377110a2f0c3f083091c760f0aab2c15b2aca15f2ae8c67305ce55fa990d3211c9a15faae7c6e10b315706ae09509061e0c4498355cd8e1e1862ae5c5ef0c2957261c1954b003a571e0ca819901ae025aae2c6730d1d570e00e802b084d16662cc85870b02330aae0d5af109e184a8d2c6c30bde4692adfcc9b0b0e329a905c3832b5e199c30886130836482cace4501969a140459754518cce0234a2855bd8da61c7aaddc667003e023421194c8ab73343c2a58cb0ab6f0b94abf553785ca54daadac2e5051156ce97b822f061e0dd29fac6d327e956c618186cd064156be35d85f32a9556b6637867b18e956ae1118ac0ab53088ca9c5597822a565a370c3830dc2056c99495770cce16c405e848b09de13ccad4857f0836107421186af0d721af4293802d240223ac10c86490cb155de05c9576ab53139424584c0a653199c9949434a50301bc03a80b1017a4a02ad3c0712b3d5696ace958f804e14a4ac75469ab320dd25acc21b04e603124c9cb59132626945b7d3f119ed1b863708423083a017a5b1c5811a052d666778d0d0a8a329a598c0710046552a370d5750cce2dbca4b872b16625324037808d16c619fc370866729922d64037808d2b1e56725b7c66716622dba9f0c12f06852dbe333935929912d8ea3482732b392d661c186b90d7a14a430b8157109d2cc6015801f0be24f824b7c5eb0ce219822c9c4eb0b61150e2a18b308a7f14fc4b745918b262dbc2c88b628b2716542c98b58ab47568c4b8854916b5568e2a7854112dd56861c1954b032a066400e81e7012d565e1c1959706ee06dc0ca526986ea0fac1629268ab3f0ddc1bc80732b31264e2a785410a96264aacec3832b3200b4acdc1572a950a2e173828aab330c3c188802cab2f06540cc80d703ed5326a6484c6ab2b0b9c1e15593858a09daac8c3fb0925563e3618705061e17cc35f558d8ce64e6aac5c5eb0cf63a9c92b55898c961bfaac3d3750e3d56161d283092671560e1118314a82f165ca0b55098c22542430c55818ce621a44338847232a390c2b3939aaaff47bc133557d8cee1a3aa91d1952a4555ee32286412af313c421f5577817e071490e54d397820b9ca6994e4a92f199ca4b55758d86199c9a645eda94e0e549ba459999f6160c662439d8ce61b4c133919910d221bc433839d073e211c3a091951c86197c348868f0b3217b406993dcaae7165c38e47b58f6a21faab1c6dd06120e0cab155718ce61b4438f428b87061eb43ee83c307920e2c0e483750336098403b828aaadf19cc32f86970e3d55b68c687910fbe0f0aab5c10503920652ab4c2232875559e685858914655596a19942f0cce4ca2ab1c37706ea054c0ab88eb26715586685955f8b023402a80c67f074a5402aaec2292aaf1b1caab555b87f6125a5f9c6c70d9a2fcaaacc2291611555e1339555a34621a434d87b4aaa71a649bf55518b0e160466b47b7820e) (ReplayFast.packedGroup 6 0x24c60ad893107160ea41d38587199a4854062848b0afe33dc290962f11024bd2936c673236649b433052cd8e4634345b187231a462d546398d1f0bd22b240ad92b917960c24a2052b9845253e418186d3244e1ecc34f858f0a4238da8d0c8930a0934feb04918c9a5b20c49df4d258502584a421c8430dd533ee15893dc98fb1b349d34c798b0233b25adcb0916b60c525eec6cb23452d960ad8b6296b70e2c3dc83790f2209841444ae78dca210e8d092a28e471c8c42185011a0d2b6e9668852959f0e5433994e48e47210c3918d0a953b0c24aa6941a94f70bac490d3fd25451c8e49087232a2e17a44218a9d19f62b3c53d8a68959f210c39195170bd22b3c5e88b5b060608a495c4acf9086248439195170bd22a7467d86d10b2e58ac42185e912421c8ca8b8a9d19f6089456d4a7b959e542453d4adb96b658646924a9d9a7e34b457347239242166442189210bd22f74ab1838b153a2b6c63e8b650e462b3c36885970e4231e443f472384520b9c33995590e461c7c2b38699267a55ba5b2ca6916ca0b9c9ba4c7d95ce2ddc1738c7ca82f0e0c013959a98fb17a41e187db18f320d4a0c4a9d953a323c63e8c79164608a43688d258b2e58825b2cb772ae22d6a56dcb6515b634fc692822905ce19ccaac4bdd8bd255945ee8a6915ce2b6c5678a7b0ce6148ca53962f11012f761738bdd290219cca3e82292ab2529ca0b8bd0aab317a443f8883106a1eac42387410c020a3c32f95ab0d2551f6582947d16b552062f48d2d97ce34b46da8b7697bb2d945ee94812ab155966478c7d18f22c8c5d195098da2148c2cb96249a4b3494ab88d3ea9032f741ca8d3e9b6b08a4181852314871b64521943a96b31a7c41992a29243056c2f488430d8214041c1959d0e4e545c999960b0cda148435c86bd242a2cc41bb920107160ea41d3826111d6031424594350b1e13cc27794cd1242585cb098be71a5a2ddcb178848924319cca8448438a02210cb0288432aca545c39386c10a020e0c0ad960b26661ae435e866d16620ddc42792012a9648541c583a911d62d6424594350b1e13cc27794cd1a2e586c3908b4f1a262f14688888106062482421c8432abe5594b168db51086545ca9d953929021b4cb15c2292c41210e6da962d2aca545c39386c10a020e0c0ad960b2666148435c86bd16620ddc42792012a960e2c1d488eb0cda58ac90a8cf517922d6436892f50606122c4408843286a179c27984ef299a3462b15c15b07064804475826106ee0ea41c5954b109e2cc43608727266619b490a8b59091650d42c7962a9b6b36d4a82562f86061b644214db5ac5a5594280960b0d721af41c1815b240223ac1bb83a90d821c9c999866d242a4724245943509e613bca66951715962f3468e82291b6958b6ad4956516ae14041c1815b2c161af41bb920104c20ea41c586c10e4e4ccc0ad866d242a472424594350b1e2d4cb15c6732c2d58a60a18194ac4b0c0cb12562394ea089cb115627844a5882b12d27f2365588e36996218ce61c74b0fd2c7254558761138a70ac2f584c9368722aacb5674b0b95652a72160417394812abe58743688cecab5701dc205847b2b555876339871d110622143a087e10d26171c1e3838b072a558ca9d561b8da21b4c5e952279bae489ca1d56198da21b4c5805617ab3a5412b0ac67328b7516cb09c5e90cc158463398660ac1f089c95b428d84520a34b04d60925455836339867116fd5676ace960aa85f056ca17857cac17056c1c18e370afe55dc2c956098f6220eab03c4b9032d58162c08cfcac0707249e252b7a8764adc9515601860657fe114937fa6fe4a8a9e2d3c50d295036a06825eabfb0b9c8c795b3abf60f0aa07c241281d56ae27b84c2ab2f03740cd55658b0231a2a91ce9b062d54362f586d70ce252c61208620a8830e0cacb954aa7ff31bc54b867105ca08949ff45078a0e52c295cd2b906294e06563921d84525432905c2271b6b0c0c9c0489f8e0a552c9008027005614a410b47b5803a009cad546e1832a36d40cb4501ab66056c3da86e116a6559444f8b570b1e482c339864b0ca214045a8952310a5227e1c1815b2aca55dc90e889f28814876ab286e10e0a0e0c08c872702b655dc2d880bd018602dc275921d264a15fc1e786af0df61bf4328855cabf71d043ef55f985d6501aafbc2eb152557d633b95b6abab1a4442a95d510a557ce2758494abe30b94348544985ca5122af7c4e1092957b61729406abd719ccabf55e188f61302aefc47b08161302aedc3b70fe1575642391952b1556ce3da95af969a56a62c08b4aab4315748e847b587061b843da87272aea56a40ad95652b5e552cad08bb7803a2edaad7c15b07061af4188857f09d6124c00f95ab822a571aad4c6e12bc21ed2acec15b070656aaac7c2e7157d3936ae388d3809206623dac38311a61ed40ad95652b5e55dc905889f1d0a1af4188857f09d6124c00f83fb2b1e571a44fc15b07061b84ad783092b5254f23dac8d30f6a393444f8598a9a72afc634867329a545e69838610a22b19cca5347b5a22a234c3da91792a0b160468251798d061604a9c867318d20b9c17b911aa22b557c3da489f8dc21b6c2f783830cce56eca4b920b0c261844940815308365674ad98209113e1902726c6e10db617bc1c186c30e0a0c24a9e9179222a))))) (q (q (q (ReplayFast.packedGroup 6 0x56c79c95ff157e2af456585972c453ce65a48aff16ae298c5a585970db2589a753c7250ab2479a73dc5e906120c0475388151e7239eca9a8a97157a2b2c53a962f0ce62204a534e7b8bd2205479c82290bd239ec95b92a3177e20cc36885230d3d3ce65a48b1f15fe2d5cb0c86730a4649fca534db58bd2328c6da8bb090f7148c43d4ea7810e1c941c18705295e0c2435886bd02b638dc2bf84b9032e17348f34e7b96ae58045e64e21906a5232694d4170706552c0cc801d022914e636983950a712f6617386731a4a1a425acc2e7072a4ddcafe858f29d1207e54b8acb1a4a57a240ad4d31a09204e3398a7a8f6b089453d440d87061ed4aa542fb85f616dc5828d1f1a4633dc368838302b60ddc900838b04c2585217dc2fb0819180e1c181532aed103668f840d1a46180ca958cf70d3b165c36885e916aa19cc38e887f1102211cb1796132a322f2a301c3a91a05103668f840d1a4515c61c18c8515c234a417386d10ce62db411495590e3e0e2c1ba82611cf6584a29cc67305ce561a29bc6d10da62f62206ccf7159231cc36882e7078e340c2cb82250e450f1e043838302b60ddc9008261059e2f3c2d381e3286a065c23d8077282a382217dd417010e0beca8b83a91a5a054c1e38d211a0233d45e489a30da2165c291811f0a72204c91b938116a50f1e0f58c79078e103439283830ce6349434784f7283e16cc05b8060881b2afc5e0960116950f1e6828acb19f22f342918b5885f7021c5b9840d05f631c46908ac719ea165c29183c7044a33d43688ac705ce15c45e4956307161c8443f8881110620d440a87410c0614dc22586948ae3489c5a943c79a4232b41e386771aaa346217dc08716e60bec2f483830ce615c469286910d1e207ca9a8abd0da2165c38e887f110220d44308815265a112c34e481f903e0b9c6334d258ce63a9c2b395d8903f19cc36885970e3a3a9c43f961f0d22211c69245718ce60e0c1e38c5719462aac2cb82e72bc50f1e392849b0b6a05b42ac850d28ca31e48c881b90b6613ac27984cb230246142b580d320a214140c388091ede0b943a4808085f7021c1c18b730e4a1b045988c75159633e417385231c4232c417d8b59179a1b74ab183af0762227c28081430bc2163c11292a3106620ec41a881f0f6221542b892b323190bee1c1808718ea2b2c1738cf916e61b0459881c903d2078c90786dd2ac60ebc44f838b05f614040c383c70fb61f7c41a88470e824a8c8c7932d0816130c23d92031c120a142258f38a41f2f345acc6d916b22d5a710cc7515960b9c8c886711aaa3472206cb731a0238840438b730819166e9b7871e8b1b0e5448794a6881b0e0c24d85b502da16346768c690fc6563c3399191194a1a4442a8ea72bb220d42cd932d081a120a8c8c7250ab2519463c81b903d216cc06184f305f64462710cb731a09355636d8c7c96e70e0c0ad8b7306ee34fe1d783b1179d34b604381eb07061b825acc5e904520c0c5ac4c7d8e4a156432786f898f31c942ac92ce87530e0c0ad8377074e0ea45e7c3831662021c0ad9217018a122c2d2943496e7505c043838302b63a140f186e0960b340c2c18ccc926304540cd487b8bd2290a2dbc383010e1c1433694ae8a03144428480c4810f021c2808d07010e14042db92152c0916de49880870a020e0ca5596051a2e33c40ad86c728f5043603b819a810f04340438d0a873b17a463e946b0ada0e722c8c6c715cd021e0438931021a16da043c931021a021c1848a69160a1b3443d410d821a24c42c8854f134516460438309126204345f98b7317924e34563410d96e6021c35e960b126217a41848591021a2b2a2c8c581179e31e42c84b73ab5248540434b6baaa617fa572c5f527f11c8e33982e72ab21c72043c723010e2dac57282291262555c6aa45b78b6e343a5b5c5e912621c8c0438d0f021b1b1c0864723810e2dcc0438a690e462dac5bac6c710f52dae0438b768e47021c3918b74810f1604043487b8bd254823e7c6c710f5165669685fe8b2308a494a953a810f021c4988d3f0b2a1644aaf85b78d8e1f3a2c8cc79282e16445b585b70cfe53d447581532b0a1b7c5b4867b27cd16de5b58c790d8e2c0c91a91b28b2b24c469f838302b60ddc90085b707161b1c3e78cf50b2a4eaa2dbc15b29ea098457f8b4916a616549364087926234fc36380870b6e2afc114933d2abd31e62a08cec8b6f24c41c1815b06ee0e2c2db8c790d8e517455e4c798a822af22dbc15b0d8e0e0c1148c790a8217142db94d518cd31e61748c710f9f17a408642e9a32255aca6540879a7e1f3cad4838302b6582c1bb86af0d720ebc1d8838302b6480447582612a9600741bb838b282e1ba45a98b49010e16549079617091619bc33d857d05d22d423e7cd3f12621f3c710854118f11f3e39183830e0a056cb05837724023a143539577036e15f4a17819709721f3a99ec5e923454b36173918f0b8e0f22936c5e924d9290e114830314852f3e36586cd179d38862c0953b1c4231a269fd5051a4217a45658d3f1262056ca7a8bcd0d9a548269fd5050706056c900826118ea2b2c6908b57045234fa498c7230a0224c468a52158d7a582a5b2c2e504bd24c63918d0d259a2d544988bcb16ca53d2498cd1f1a462d8c2f4838302b624c41bb83790d7a098471b858f24d9) (q (ReplayFast.packedGroup 6 0xa148494f1b9e360a041438f309e373c6c1419086a5770e3c1b247b182b21ec273cc7191cf2065a95cc5b10af94ace1c59198a52b43f47a0828721312e4e01a8b92a42f06f49224df5804e37d2713c197033601c490b80f31c4e013402d926d87f600b2934c4970be20fec30b523581d6048a913c2cf04f909ae32e826aa42f00ac0138703248a22c40609215a73e016a907c407092136ae1a48dab0689479e5e1854b17610c8e3698322a3a7314c1c68bf4a3230e3c1e25185ab2a3a6c9795181891a13028a5d12322961c6c8a751458a4e05648a28e3b0afd45162bc857b092605648f94b0984ca2c22897c6af2af52eae36f8e7b0d7d2e565ca8baaa1df088c12c505184464bca824cc73071e30b27fbd5051a1d3fd61a48f6f81fa1afa79cc0b501660ee2753d10521420a048774db59b6a451273dc30b1cf526b602489ac9cf70c340164def85aa093a5d5cc0907322eaa6dad1490e3644826a7c587199d148e2918c729a6b56e46914d2d985e4bcc5ab4cb3812213125c4c38f072a2e22189c31307fd31f6026811498a32fec1cc8b9c972b0e541c78b9497bb05542bf4bd98f8222025e7c6dd16192dce07a80f70d7d2d661a886fa8a6f1b1c29b4b31816e03040fb4b0d861a0d12584d2f3071e527a57dc2eb26ed227e1c79454903f02140cb47b18a4e15ea323c64710a91c8e3648d348c070e3c8cc4511871a2c2225ecafb07322c321d4c3a718a10d566338c570a8e2622146ce37286a1494249428b8ce6147a139c14d04e6021c29e872903d6177c30185e30a1214441c185b302b60ea40cb86a9011a12f49a74273829a09cc563828b102a347a139c14d06aa14f41398309051a268c1c187230f6217a45ec8b5719f208a45ee47b18bd22c7c63a8c6704521b1c33985970bfe4b1c38e472398d23414ac795ea851b05341aa828d0a7a09cc1848383103e2afa146c35505160c2414642738612021c1c1815b04e6485c90083770a125452291cc670a9226221e3c99b0a9233b2146cc730a460b9c1e3828c8a47348c5aa8c7319ee08a436885970e4509ce1c1815b2402552c2918273179d0a2e0a6835507060c2459880870e4a558c1d883af051614f428085e303d20182145c38306aa0c24043870516e61b0436e889f0e4a558c1d8838b282e143463c946518fa07240c281870b6613ac261840b082e14a435f85e50bfa20ec41b87e105160f14638428b85164ffa244c4c51bde12248f6435586aa1ec40a64a438aa226623d8c7b113472af42a4895c8f631ec42f4881599ea15244d147b18f622d245df822925751ec6365854912da08a48d14601957a1514555458d995a151467a44b598ae15146334355896a0d52291c087070655dc0f185dc896b12d46968ac6896b053404387250a7a3ce425a83012bfe2d6225ac4b51e720e0c5b988150a462d5c5ec8b1e8a4717a46da8cb30a46151c5218978896b3ce4043872507061b042868ea718f2519435886db0392078c25a8b73030e16cc06184eb0776130c1ba840b04c216341148601106620ec41787b12c264634ad6458d96ae2c7c57f86730b1934b6531960f14e934a667a89a30a8e32b2659cc6717b233e2573ccf7134a151c6574931a9b201622dbcc9f0b0632ca2c8c2610b2116560ad857e8b2311ec3324571816a02cc1dd44b5810e0e0c3828e852aee078c25a440d8cb618fa17dc5e90cbd0a362b88d4e829b05341ce828d0b2a0bea1cec30908190a363828087029a1ca41c1839d0d521c6418486bd03d60bec1ae866d1a5a0a321cec14d07520bec1ae840d051b0a3455f88ab14c629d41ce8aca851b0a342c8440da82e021c39481eb070619fc1d283eb058a09dc934801d12610a361468aff081a2f32146c6cd29a22d5c146943e8b232d2c682840d845216421d4c15b07521032146cd250b6e2b9a0a6c2fb051a0c240a6859485d3047c80c414d85f60a340a683091a521aa41c187050cda1c6473d82e8829b0c2469482e90dc60532694cb1f152e53445ce469d85920eea2cacb53158e53445e4428d851a0bec1c1859505d2159e5a98ac72aba3482174c2e90ace2b2a174c5e90ace0ba45ab459598e21a7454b42e984521652146c38305f6056c1bb838b2402098469480771ede0a345a98ac71a4208a436382e8851b16b45ab828d15953dbe58f8c71051a2a5a2b3ce3310de1d0443488470bd251ac33986910cbe159cac74f49872a0f0a692c67323de38ca34ecc6918ea349436386731c662b9c34885b78502560225ac69d032d0bee17d85b7096939ee043872906121af41c1815b1c6e15fc2d385a50ba601d424981972bae007c05a80968d3b1c6425e85e0896b1a7425a4d2d8706056cb03857e8d3b021c0f58cf71a3e348c6968d032a561a72696c311070621ee0ad86e0896b0c241aac87b16a9053618483110d521af4043838302da1c141ae815b1c6e15fc2d38075091a04d4acc83550dc200bc04685d30b9a17447a484b522864064824912f172605348e9487b9592347c5e58c7310f6348c2f492b890f733dc5648d1f179621ec68145b79a5a16da5accb1f15fe2d5c5ac8a629a5b021c392838306120c4473d8f6f03d634b41b78eb507d208c467a8ac716a62f244d18229023e3fd437b8ff69edf39ec1848f3998e234845638b5317920b9ca974e7b86120c441808e7b1a5a) (ReplayFast.packedGroup 6 0x199c30856b385564eb415656b193fe162461356af805214942bf96370af1535e39585b10dba535ab56cc6b0b122832b55c589145d5aa6612858513fd4c7e26484c5081611ec98f56a787025a9c1389468ad4f00b40b0959ea84f0e04a1382a8ad4b19ac17894d50a02122c26256a38e0a1c0c61d56a18556036404a459b871e166c8c8569f871e54648c8569d85264af28efc57523bd5a6e9cc8640ad3303ac092568dad1a2d3ab4bc2271a294aae36692aa94d32dc41128a6895c7089c1118ae2ad2b1a6c18a5691ad222d243618cf10d82555467b56938d861b0432d56918d8633c41138b48ad1f1fbc40b568d844a298ab45ce630fce3972b44c6c31a0e089c5a6568782b653d2b1fc4b301b658fab42c1eb0bbd49e693c85fcad071d249b856818fde1f92b3fc4bb1be159f60d69234930b010c4c25535807254d2b3dc6df069959e6182826506d1587eb0f8e8aacef089c98254b18dae52c2b3ad0cd20360c7c8925673975243ba3ebc7d70f655826b048288aa130b6ca845671844a4a8ab37c4070ae612627fac345069207047fa812eacdb08a4aaa566b84e20deab34c2272aa9599e3348612accb13f434a4f31837e3cc2817c1a7035640bab31c5c103b9598638b8196a87f00f4a1f565f808e39dab2ed21507f6016ab2dc399060e0d8ab2bc6cd0dcd40d6279926a9def595c81a8ef6acb3199c30c54ab80e60b44a55565782f63bda821c17b02de3bc2602c06b00d2410a5d3cc95180a0e645d3565584120cf48e356538a5e5392b28c1a301a21d729b7c2d104f94be69b792f8ac9f176c07285de9f033e047684f8d962e3e2e00f805c9f073b5c7c181711f193e067c581711f013bde785816f1ded40d60ba903496f7088c1128b7aa3d747ac34a564dac9a2c1c1118a7cac9b089c1128a58ac9703bc0915649870e065ab23c21704e95916275857526a1590e2759350ac830844316824e9fc73f8c2998fd891cf085c473563f89c21462b1ec2bf0ff558ee05980c10a3158e623d857886cb0c1c1b25637837e058ab1ac1c3026558ce03580691de53d6626984dd1eb10c4e015802906252ca60d08b29024158c609b8ecaac5f492c2f147ed8fda1d426d9c0e11b6558b60208235045e291e334861092a3291c4a881d7142958ae06e81b503ed589e39285e295b3034456c56258bde192c309562384220b34126561b90b258660209617816a0162b0ac253017e04cab05c03f0229581e06e81f6a6eb04cc09880b31493006c02e49bb89d2100422344ad895a0a3a4c7d45505d64dd24a9c953191e263c0e78a1a92a7254c52481cd1375254e0eb81d312a55806165937d237d31062278c40abfb56b42bf857b0c2a57a61fd8e3aabc70b5412954eb8b4a53ac2bc55d986fe15ec2bf84eb07f60ea4acf5555aaaa2dae34b8b6aaaab55543734237809e08daaebc249045d56e6364867b0e3956b635c857b0afe102471d527fa4fe1c82ad5c4eb092156a64ae854f1581569e4d18ac8ab3b16740a592911051566e3398e2125454bbe33b8e8f10ee20d41c5885525dd541627e840f0d1e4bac2fe5255a3324954abf53a59d1649561c595049c4b0eb41f24877a8aa4b1c747435f8ce61b1c2f5826723324e6cabf95b710d221bc0d882eb05be0bb442388390e82389498b86610c3e1884abe84d700aa0fdc120875d040e05ac9d2856d093e120a103c35f040e21dc92a55098bd220c441e95090bfd4ace33992b307d60b6cabf548fa91e197aac7c04f1e7955de39285590df155c630e9138a43f1b4c90f922aa53706cc03880e52535005e1fa803b002d55be0d7852d246955ae26d935caacb133c297935c93d703840e289eaaac703742f1555f80e60b34062555989aa0fdc219555788a62eeaaa9c0ed033e052aaa6c0f927950f2e1ea83cb0e312a460d78a90aa6b0fcc2268410aa3354643ed552fa1920c7c891552b82b61af41bb5523a24e187488f552182b60e0c1bb55198f8a545e1828364a3d747ac3735515860a1a7aa84d613043a0984152550585b60f9aa44c5e710fe2204441883510821d04a44407b806201eaa72c13729c953a60488dcca83f1ca4a0f54598cd65162603c1c5180d4f1e06593c69bbb03246ee54058cd2501208ec05102394a36028928c9ba7068c6e953a380a24e8aa72c1a1246953660209230a8f351e48e554d585e60bc406254d3809a363aa68c03f00b9532e0268426a9570394965549f84de0de2a4cd5232321152e656854b1a15523615682ab05e209f2a40c67f074a0a441f55473810a51caa3ec04300bd51ee88290a104ae4322a38c06f00ea131aa2ec07100ea15faa20c6af0d62040a631c38300e201cc05c80bb18c6569aa1fc0d5012d4d3e9a78c68a85f18ec35f5417870e07ac0cd54158dbe19128f3d1e71795125e24b805aa80b17cc1158612a7ff03dc0cc4219843209f29fcc0b528e14f9e0d99244a7bb066c0cb80f30e9d4efe1869244a3a7474c64c53a7805a055cacf4723a80a1c8a9c6c1b71d094e061c7949925e533162a78cc4851309941444e719ce20f12878d0a51e960a1487853779696160c59e534f8b06317a95dc305257546161119184a67b0a045d6526d8e364262874c07100e64802843c38f23094206388819a9e4f438c79390809a9f353c6874f3d80ea49b2798c1c506ed3c6e78d90e91e7a))) (q (ReplayFast.packedGroup 6 0x3b649bd852d087e118c76b571181a25c22b7cc61b24b63b44b7f925b1da20304222525ba4b65c429e7c44b187d496eb868ed5099e4f3c75e81bb1d7e01a40ce8a551d8a014c0da8ec101a2070476682bf255a4a9c0e18ed9018202fc22497151dae14ac21b925b0c365be2b8ac4771db54f3e9e78ed72e2702cc3b68edaa79f5c24297970d1daa113c2e4813b279e20763b8881d0aa95c36b898edaa79f04ec52a8ec5024e4f3cb86563b88ea030405980bf05f2360c28e875b2c755c4e23a971181660182b87c21704f95c3618f8eccae17033cb84c7951d814f3e0ce81c1037a071475e91c3279e3b62b83d6ed1d995bde06080b32deb118c6d3d3eb00b9295652a8ebd016602fc02c801d2dde093252aca551b4d3aa63b887f9086d369e05f8da70499295652a861b0f2a3b040598edb0c5a18c476e8ed11d5204ec03084771dad3aa60598dbd1d9e0c743ca8ec12dee13741f980d108963aa421a8ecd0fea06f40e291f523862a4476c4a55816602fc52a824e8e7b3b5c05980bf0f2a3b0402c813b003a3af4765873d1d8a0ccc126473d9dae1e54760813b1d7a06ec75f80b3057e1cf476d45a18a5655ac2d088230fe91cf66de8ecf00c2119423a8ed11daa034439e56e38a6610da754c19d0586137475485331db206fc75f91c300d24a32754d3a31d5201ac0078ec70872186c93b526f863a09328e2c1c1026902be07180aea3770cec35f83ff01fa14a2412c3f708691fde22f8f8b23751e5676d91c51da21fdc76287951dba071c4128ec2a38b1194a15482584ae3b2c8e28ec88d03186cb7a8ed5059a3b1c03582c71d920b5476e8051055e030c05a926f2dca1fec41292a70f0a5c1c340865d1db63b4c3188ed1086e10e422483f32dc61462b83c0c3017e1c6c76c85b10b6a17442e58ec11dae0f0409d81deadeb0b1c76482d52de94dee0d68051063e003495692e724ce0044121400d801600349bd5705855e0b1c1648ec51d9a080418f934984861d849a457038c5a3b6a7b7c0fb1edd5c0676989bb1da15bfe2328edaadfb006403a80b11da63b6c02e84751daa11946cf8ed0adf7037c06256e580d60aec95653b185660ae476493b11d8d46de20091b6a36b0ffc8da4d9fade2367a904c0f9025d367e0688055099a01b49048ec92c82367c95681a3034a067c7668ed91d7e01c43468edd1b8e312a904d6e51db2370c9048ecf01be034426693ef00b23b5c00d8c4110164a9cab293191d795b966e1920901a213342e0850510164a9caac852b27de3b5a6cfc4cd07ee4a9c21a861b01a2015403696411b3e3b640d285c10ff6201cb72868d016a02dcb7cc6891db9367e6cf81a1033e3af46f08ebe9b3f590402a806d099a034497093af0ff6201c6cf80d1099a3b5c62092092a3711bca3e4d9f88ee4814761951b1da25be42da926500c23b3c05980b71b3e4fdaa8dcbed0c62546ab7cc4cd100e4994767920908961412b20c2af05620acc15b8ec71d8a590476e56f188963b3c021844900bd5b9626785051b7a48229aec3cd1d95336e21f80b700b9270e26d96e51db122de12b8ec28fef1e5476e82d50c5a093c00e91d88f2b19bc3ca8ebd0fee5be476447f79b863b3c26e96f113863b5c9ae87f70e76051c7618cdb058e22da66dcec5058218740fe82431d960c7c1ee8cdb1d995be606e806108ea5bca3cac0dd0f2a5bde76a847500c11e5676e80dd036a5bd476491d900321e5406188b7916e0f747654795a7324eb476287951d8d5bd63468edcade71a3476a56f1ade2361c75e56f18a5e14cc76b8ed908ee17342ae56ef86663b2a699cd3300b959be275966eaddb0cb476556eb87ee0fd47688ecf2dd3116403156e784ae3b6c761868d100a3b52b72c4d5099e3b4c76a807513d55b8e2588ecea3a715d49014f598706066a6e5c19d02651e5676d96cd0892370c767846508ea3b447ac861d07e61e546e18ecf01be01ac16080530c3a217c26e83f3063a1dac7608ecb1b963b34030844908ea10d4b5e8ed48c4b18a43124f7f88ae274a77bc389010a066a626c54f1a0d300677b8f7e97df31b41c78c28974f2e9c626838d17dd2e965f58c93071a31225c7cb8f174a0e646014b8f872a0e3c5c74b91974e0e541c78b90972b2e548e94ba397460e6460055a9ab522b227edc95d139a041c5314fd5a4123f52703ce071fb6129476a4e07895612747694dad9c1e36b4b6f8e06adc31b0c46a4127834214bc09356df8a5e5a42b4bc6c12d2d5b76360835b1aed5a5e1ad8e5aad135a4436096972d1215045aa5697ad121b0c36085412d2d5b6e1fd8428adb346e49d196d7802610ca5c6c38f072a2e32b6ac0ff02c55b4e127834ca9a30384a684c7b979a30bc1c68c74986730cc5ed838d18f55b461c38112ad9f037c03156cd81be018211bc429005608da97cc01d005610a27c1c58b19913c067808f829baf4be46eb52b9804a008429440b9817a02e403a807125715b2e03780730e1e1c4415556c9850a0a0c7ca50e986fe43a28d6c66b235952661829498ad8f07340838f84ad8b1b0c33491fead87199c940841d28e13e06039807106120dea786cf0d1f015b060b881daad7f4a9c21a56bd8ff25942b5dc0bd017216c299dc07300e20e041bc485b90b64cec9a556b985fa0a8a71ac6671c6951fe113947f04cd5ade33995b6ad6b) (q (ReplayFast.packedGroup 6 0x3a4010873d018e5c440628ed509ca138476c8de51da50cbe0138745065e5c2c9f98ec8865f1d143d2802710da0b3416982c71d8e3b34764832f104521b63a295488b5713942e585aa8f4b1d8476880210e7a132c26e84cf1dba3b5416a80e101891d16013874505a65bb412647459db61d14b88970b1daa4aa476447459d9a3b6c31687a50ec23b4476e84dd03a23af40d38069058203a4973852f1dae1d149f78ec88e8b3b3476d862d1dba1e943b08ed109ba208c763814906ba512a0a4c7611da2074475e8069034e03a416092e70a5e3b5c2998ed900a24c041f692e12522374c1d081491d820efc0b6874490471d8476881d11d7a01a40d380e905824b9c2978ed70a663b64028930107da4b849488c8706c224040b68dd3077e1d1476047a58ec23b4476e84dd03a23af40d3806900a20b040748029004e1cf418e84871d925c2c126962325c2030c763929106c2053c2b284991da64d2c3d1c5b31db11dfe1e683ba8ec35bfc014801b19b51a2605b843e8c67074475e80210e7a27ec0738ecd27320c7c76246258ec240e2243c2c7004e49ba197c31d04a10bd63bf83ed0f4a080418f886d05c624020e8c1d10036585a0e8c0210e7a0bd406281d11d9a50bc76284871dba5b9c7648ecb065e0f342b8448785ea3b6c07e80fb1ace3594312868885eb0744766942f1d8a014c07c8ebf00d203ec16080e9016e132c3d18633090e3b4441196e71d923b2c6b683cd06f60bd2243d42f1d8a1e8c3198ec7099602dc02980f91d7e01a416084ef09d213c476c8ed31dba06ac2b7875d02d65bac24348239dba13cc2768ed91da606ac2b783f717721d743be816b0296162c24147a383a23b34a178ec52e2208cc76a8edd2dce3b246cb8eca8c67074476686331d960cbc6e54633899602dc0e88ecd285e3b1402980f91d7e01a41608bb90efa18cc76e96e71d924d7417e463381d2009c27984ed1db23b4caa7934a83a303e475f80fb01d2009c1c581d10c661df441184f309da3b64769934b06c21e8a411c1d101fa03ec6b38d651046189476d4d758aca16ca411c68903a118ce0e8823301f23afc0d4942f1d8a014c03480fd01f60b046b38d651772208c26784cd1da23b4c31989ba9047074407c8ebf035201a4160942f1d8a014c1198bb900421cf42658801818a038476a423380421cf40639711018a139c76a41d181f23afc0d4838b01f603a401080270e7a3b7411980c72e22031476a84e309ca13847688ed91da61c6c2b781d11002218c3d1d6ef1d8d0746b888ed509ca3b642708ed30ade028c3be88230296167c0b685b503a247f476042339dba08cc07c8ebf00d20b040d4942f1d8a014c3d1875d02d64c0439d802926ca3b646ba861d1da23b6c4dd844326923b4c22b8ed50ade4fdc7674d75871650bc76280fb01f2009c39e96ef1d8e35d481c53658f4600a46058ed12c6a50bc762861d00a603e475f8069058206a4980873b0716009c18e903926ca3b1a3d1c4dd09b25c02119c73d04661b7c09942339dba03e475f81a9071650bc762805300d203f407d82c101d200a400d80271ace359435f85ef2dde3b1c1be820106c21e8c436826d04fe197476996f517721df40a782330aca3b0c8f682251db21c6c62456f58052008439e84cb09a613742498ed51da2141c58b47a380d20b0407487a325861df4970814f09ba13642b28ed124063b4ab77c27d26c209daa17d6ef285d553e1ae827caa93009c127542f804e0932160c2c1055e009c12682c1285e3b741619706a85f0b0415780272e06093a9d8c635285d1e069b088eb06f90b0615780210e7a3b141598ec92df63b1415c8ec7055e009c13e82c11dba13b476984f31db24ec476a82b91d8e0acc76482bf1d9a03a41ae83711d7e15bc9a5878102d64fdc7678dc31db54ec61608edd0e7a139c9d8534988ba2c5a8e1c30b2a92553a49bc2c10a6618749a446798e7a04ba2d0c5c1034a3b4426786791db611dc76b86770b4119e62e081a50392163c76884cf09ee3b6c23b8ed70bba14ac2d08679126e470ab5fcecf1da20fcc267805500ea1124b88873d09d65bd476e87951d82037cb7d9399275a0b247628ec71d9a18740d196bf2dc95bd6275873d27470b2cb7d462b8c5626ea985c4f10e7a0b2cb7d801918723b6a1a5c61b1db611dc1a552cb85ae037c98552a988ea039c030526785964b2a92dd6e71d91470eb8880550f2a370c7608ecf034a112c954426b857a09aa6d3d3a308652ca60708060903b1cec81c473d8e7a112492d8ed1018202cc6d3473dae1a3b5439e84cd1da6496c768881d1dae295623188ae903b2954762970d1daa1cf42688ed9038a3b340e18ebd063e06e476081bf23865c442e4813b2dee2ca239ed70d1daa06743ca8ec10e7a3b340e081bd038a3af48e18ed90b82499cb898ed70a5a20740915267a4b63b4452a8ec5016604ec76b846304d25b3476182571d911cf6b868ed52e225be4b8b87951d82496c7688a551d8a014c0ce80c101660afc5dc878b24ce3af40e18ed90b825bdc0ef96f50e795bde05980bf077e0f0417e8ec88e7b070c39e8ed8a4cf295476280532e1a3b54b889717033a0afc956926724b63b4418f824300225bdc946813b1dad5c5eb868ed52e22496c7688a551d8a03040368069014e3b4c75f8401037606f40df8ebd1d9a) (ReplayFast.packedGroup 6 0x46d21dec54118cd0ece22488ae8697172c8e6432fac461e4c15542f58bf6195210ac215049d00360068eda840703843fb414f856e4ab2006c2f51dba0034768814988ca027e4e9801f00bd003617a8edd04063b24b2082a71daa5c443ca8ec1013e3af40d08051099e07f476b8477001a58c4a3e92051d9e3b0c0a492ad254e0d2c0e8414980d63b1c12b8ec50c5a49da006c2a71daa1e547608d9f1da6027c75e800d0e7a05242998ed9029e01a475f93cb0aea3d64922414f8f2a3b0404f8ebd054e3b54b8882031d9259040fe8ed708ee133c0d08051255a4a9c0a79205116e3b120a4c7951d82027c75e82a71daa5c441018ec92c8207f476b8477099e068419781492db10cbe1018ec92c82027c75e82a71daa133c3ca8ec103425c440fe8ed708ee003c6d38149889605220fec4cf034204ec227852f03fa003cb6c42f584063b2415396f283fb04ec22781fc858311943188eb70889080e3ca8ec12dfa080c1608edc84070a9c76a87951d821cf498582031da2367c76942c1ad9a370c76782a71daa1e5476084651da216846cf8ed92d7e3b4a153c4751651080e27693a283fb06842978da683a3133c22582a6829f133c030926500be02d4767801d08960fcc127861b086904a61fc8f7e820719ac17c409f801a19e200ac0e724cd003601487611da2005475f800d0996136c26a84cf1db23b4c76a8575092216bc2868b28801b5c2404f81291dba040c0068ed9029e07f40e88ebd058203a400d81a1040504a600d8129240e3b22094c2f52dce3b1204fc1fd05ea3b143b08ed103a23af4160809f065e3b7430e937b1d9a0b2492d409f818607f417a8ec5001a3b643b08ed103a23af4074809f2e225c2c76a8ec90c660b2c16281291dba3b1c3b7861d10390cbe0fe82f51d8a074475e82c101d20b5c1688ecd1d8e06b418f93d083fb1d8476881d11d7a14bc76b801b03f90bd60068ed905ea0b3476382d51dba01ac16082c71d925c2c0e88ebd00a20b4c76681ad0eba05ac19780c30e7a16ca197c0151d7e1d8476885650aea218c76942f5802a3afc0808029003600840138d671aca09341278bab0c4e3b6a121c4eb23bd053e010873d018e5c4406284e51da90036013800d1d8a053c169926f001a3b140a782d303a23af40d787611da214cc00a8ebf058203a412192e700d63b1c1b8944a8487009c17a414f801a3b140138ecd029e090cb858ec9058e0bd63a2861b049d090e76687611da203a40e88ebd029e2a44949800d1d8a06bc299805105824b9cb728ec7059a040c76e82338e3624f20a7c00d1d8a121c764970b063a074475e81af0ec23b44299802704a21a04126400d83a23af4006831f05ea3b32006c14f1d921d8476882331dba187412181d11d7a06bc29982c101d21d1400692e685eb053c76487611da208cc76e861d04861cf418e877f1d95090e3b08ed103a23af407482c505923b1c766831f0c4a2a42119c14f1d92074475e81af0ec23b4429980151d7e0b04074873d059608cc08192e704860c7418f8ec11d9a0f4407183b302ae07ba081c0151d7e00a4013806b00da3b1c0818ed28487053c76482cb0466074475e81af0ec23b4429982c101d246e49739631063e4b2c766414f83a23af40d787611da214cc16080e900365c2c3ca8ec12dce3b740a78203a37204ec76b81fdae2a017a0a7c02700d63b1c9b780151d7e1d8476881d11d7a03a41ae83711d9a0c7c54887351bb5040e276827d02c2126200ac7611da2074475e8051058201a40d380151d9207f4b85861b02063b6429984db0eba1fe4b71843908920fcc0a4d47d1d9d040e0a48ecd002a3b2408187611da2270c0a48ecd0042005476481030e7a5c2c12180c503a23af40d3806900a20b0407492e125220bd418e83bd06ba080c0a742f580d20cbc76281d11d7a069c00a8ec92e16095c76187611da20b0407492e70a5e3b5c9028eda82930054764832f1d8a074475e831f0291005600a8edd00421cf416582332df6090e00a8edd03a23af40d380690ec23b4402882c1099613b427984e70eba3b4c76c8ed50ff20bd20fec0151dba074475e81a700d21d84768805105823b24b8582430eba1fe40fe84ed09e6139c7698ed91daa0bd61fb85332de210ca0fec73d002a3b747648103004207f2121cec90206005476e80210e7a132c0fec68b01890526081970b004e07f441181492a9e3b1a101c5650f4107f63b08ed100421cf426584cf1001040eb8580151dba0cbc76281d11d7a069c3b08ed101d21cf406182d705a23b34763831f06c20bd4411814f09b615943d14015865e3b1492d810301861d84768832f1d8a18740e88ebd034e03a439e82c505923b1c76682012e0a0d8418f89370a5e217c00a8ed91dae1e3cb8892911daa4f8c0a741038ec23b441978ec50c3a074475e80e900421cf408181fd018e5c44b858745018a3b54764831f09ca13847668ecb1db23b4c1e68a7910b507f61978ec524b6074475e832f1d8a0054765831f1d9a040c39e877e802b1d8476884dd03a23af40d382c100d201443ae87f926021cec1978ec50c3a090cb73801503fa3b2421a8ec30892229a081c7611da213741978ec50c3a07440a18ebd034e01a402882c101d20c7418681030a421d1498092e70e7614d4b73824303fa080c3cb825e8e8b1d8476881d11d7a)))) (q (q (ReplayFast.packedGroup 6 0x2dcc21a4f11a22607f488b4df988b2292c83b924b20f2133c236907b1bf20104b708209028e586c02c93db20ce0c7405880b5018e3c4492e80672dce03a418680f101e603dc7f7903b276214bc0d3907d056e4b9ab73d30704695b8eb7188d4adcb010411a48d580822352b71d40108b24b5ab64c3332c3547169ce85ef23895b062f181b90bb540ce02382349fcf3f9c0cf81a71fd53f9e8198fe69387270c1be56bf805a093c1268527234913b62768def26a2149c9d856af8c9a5002b47c4ed092550b69e78de99bd236ea50dc07328592826232844486df06f41b796d491af235c50d8a08a94f127432f52ffa5fe1b928cbc37f06e9464e8c99197294d121e243805cac3b0894b0e56858b162872b3fc58b132955c68a995712199592e4bc8bbf0a922f2a32bc65722995906b64800cac6743ec7b58283222556ce1da95991d09358617b91029abf357c6b04f2b80d6019c7954ba99752097a487c90f28a954660df84eb248e00a49cf4971812219aca64496b9d7e19222a1c1432a3114fe29f8543169914fe4b5853f12e10d9e13083668a8715342a15229871a48a4ad956318a9a0502ab5c64d27390e6e1c7839aaa3354641e2439b878a0e6c1335315934e28dc0838b56a38b2dcc9185179a80a45e24fec04f13f9235e46b8a1baad6286c1cc89ec92d34c548e28968ac53269451a810716a92be61ca838f15f157061758c98ab670e341b2556f946e1624687556b871e0e344fc5553ad5a0e3cb58554f8d763b6aaa4d12121fa1a348935547860a542e113937ea9ef0c149bf5499839a5262a68c6bb061a45e2a46c38f131d5206ad68616a38b27fc0838982974b3ee4834813720210afe15f82bb2175087e10e821e971f2e3c5d240fb81f64712a39c6cd0d8e2f6a9aec19f26b9519e26d96e283fb03440fe41278276049aa32c48d2d5d45160139144a88b0e1ca39512f8d7244ba713c7051c4d09ce2fd8272829b17ec0a6539589aa4e526c0c6a51b0150be0738f7ea7fb1ca4b4253cf899e4f3a699c0df1a6535ae0738d6aa74301bc9d0536d89da4db29f9c1392add4fc6295956a98c705bcaa94025804a318a391c6e30e454fa63929464a7c711cca6853d180ce58ca930c1bb24c14efe06d967e823b112c08e53a787064e9a9dec38529194ede36d9466a74706e4097514580364512897c525225d389e3858e26a7330e14a404c638032318a391c6c70e452b9e5218ae6a7234ef491a4891915e2244262537b81ae37c29b2c0d727d148c60259230a6bb0324b60534d834e592a946c251049e0c74157928ca3db15d48f642d185a238426c0c6ad0d761acc6c0534b8cce1434985c41d09814b8e23a846f272d4b2e1698252a58f4aa404343218f820c82954c66b269949be2fd8652a4cf082c9b7525b8db652149b4939d05aa2162921c64f25c547f693b8374a3df17bc9b493910c7d072e0e58568a3bf092410d51dd8cee52249bc4e93860e4a3a3d2c729070e3a4c3d251d7a3de1b9a8eac1052c51473633b9198a1e708ec12e50eba7ba0ab2873c1c921cb0bac9e250898cd6388a174c54905d1421632592da9ac743cc7a682832211357e33986771abd35866b086711ac5420e333848d0836131a7bfc4e70a3934361728d0c9eb30e0c0ad95c69c4319cc710932c95b72b6c3474a439eb215145214f59932215246514f3f8d821c9c9994319860a0c6279ac38302b6552a78ed50b1d1d3b7611395469db70d1c1a482d304290d8685d8361217d3b6617591069daf16244e647ed806a10443f6807c9dab08a4769c835246e3b46b4a85fe9d9f4bfc7194ecd8342076a765c13d15b13b2609e91ce9d8f041c5064ec58c5a578a761c41d2cb1132e26c84ca9d8301dc1418f269d7f101421f4117803a045a6a4c0b51a913af62678874934328c44d0810716a1026606b80989d6f46cc963932c9cef1ca499940ad8ce6584a051c555102e206c3f78789086602b405181da9c7f136c2df852b08665a3c2aa4de589ae16fc2ce4739827a2b6439c91ce9bb7135c8ee4045832e01140ca4dd38096011c0cc4dcb84ca25ba3e4c6610f920d8a6cfc0f302c9365e02280949b0310142214b9f97122e7a3adc6a10d561d6a6b6c02b04f5359e01a80c902e247540a54d658082017a686c67727fa504a66dc4ff0d1d32ce5b38a6728262da2643c5ef0c9a57025b7c1cd020e51e25b1c38903292a46ad9869094f323acb3d49c3a76e0dd249bca2b020e2d2a2a7d3f116de153c677490180ea0b54a7b48b789c212cc24a486d80ea13ac921486390c60a0c142908d09564242431c863050e439425590e690c7420c25590848b5f16bc79f8f1d05023cd242fc70f0e2e0f9a42dc50d0991207640e89a490470c249df481da88a2672400c6af0d7a0d1a3fbc4310c451e9639483871c7d1e8e1c3837f02c51e5e36e87959bc20d1a3bfc66b0a311d860a183610afe11ecaa0475d8cd2185a2c9c3830b250f7e1ca826710e60bac1ef4745881611eca74473d84ca596a2c9ce370b2a3cc42c9473b946a162468647358cd6021a340cb631a1919e63358cb28c671aec35683448c6313440d887fa8c4f12dcaad414f819e053a312c38707d516be2d790eb050a42522d7c287050642222d0c4b31cee007ca70453581a23602265c3f523ad121e05a824c8487173412144358412) (q (ReplayFast.packedGroup 6 0x2abe55785811559490674c94ff1d492cd659a85871659483e16d8ea4908755544218b52a2e30e248b844f989f20a924b5c6b90d7a25aa8f5c0930985478e0f685e2a38b211c41f51bb8452540c6f55189839a0f228c3d08904e545fe9ab868ea2fb08749514fe39fc63df26dccdb90af945ee0488e99272e53a494d8198a2ef0f0c13082db261145ce33594c2a2e319ac04882aaa2a71d04a848690a2230e141f740db81b6146287dc3832a56165287bc8552bc941f60e4936a9caf0e0c72b507b8622043a83ccdeb2bf6579283bc38307122a126e6c271012241dc1fe84071b9941de1c193a7005a0dc49ff4e37a86638dc138833aa09b4f9c0cd503b836606140f7502f86e249f2816c6df088d40ae299942c9edf038ca274ee79ede04ba76fcee71dbd40a61f98410a03744d4864861d229d406639483872581403e2c793fca00709049fa50018cce4c2a7f7c2db23d53fa62ac92329ed719c4af24205870608127aec38b2a413c460778f109e5b133c2194f118aca052a77fc83526593bae24f842c9d971b8c1ad4ead88d6185a754c6c90ce2475a752c389012219ac1564e89871219a4a574e7faa5e40626fccdf92139381636d86fc9bf318748534def8ce21a3a40fc1e7103d234e02688d29bdb373c07c8eb5037656126f4c6bf06e6591a6e0d08b0dee424a6d3c41d2d69365e08095c6994f543465386909a6f1944ae686510df21ab430a4c05a94e1a3a43ec87d06492b8e2f982090c2529a60cd8717099123565718a688eb31d6495e489380e2514a425d0791ed6377c7ee48258e1a176a40ec81d1e8e034c79b481d8196033488147939e9605ec839475385023c52214c429084e199c9ce468987f21164344463fa2e245dc2259182824304846b2463b895600d422583f303a25a0420946379bd20742007c52f2db2003c6d3463580ce01b477f45738ae613ac907460f87020dd22d1c67319d5153e365947280ff13342508505112601fa276c06b00ce01b479644d38a9e207221bc52f285910ae7f790270782403a1a0c52b20290cf638186bf0677149c292802c8243010402c80b524ba0484104833b0c5a18d4b16433b867a0b0419d433dac36010402c80b524ba0824b5782348677010402c80b524ba048410486372c590cd6335885a824311bc090419d8a9e2532093d1010a5e400a092c4cf09a613348b94121a4960494090902d24965b248a341218082082411a812705aa21641048def0c6a186c31d81470682112422c8121024a0cec26780412dc21064307841d033a01cc69b94d12d7e0cd48dd8f7d2056403c7f4882501a61fc43a4833d1dd60a64a1f433d806205d48f1419d824e067405e938e833b183c20c812705aa21641048def0c6a051c1a08459024a0cec02096e129a24c1c0ce965501fa016c5d5419d883237bc31a861b05aa133c02a84491b8240ac80790012d7e0cd4036882501a60ac47f492a7255a06749c2902e824f0104104842b067a049a215c1470682112422c8125067610ac883868d22a510aea04861b041209341579241099e01540e396c91fde40ac813806d2d7a20921a0c20900824f5c215824d018608d41fd834088570fec1048041067a093c061823506831074249433ba0525b2489c4125ac36048423684592496112402096e104120c740928fdd230645d475281390a5e5a6411a87710832183c20e87f92ab245f403a8f3d29a213b4a009437049d04961048041024a049eb0b824e824b049c23684490c36092c19d84cf024a1dc43fc842b28ce10dc297907b231203744364125863a049c090846d038e3e3c83d80eb027214bc092433b824e11640e39076866b1064038930702022eaa093c12108da1164925844900825b840d0833506760c741a08d3724ee186c19e8635024e168c3b892930ff21e2431f91771d9605b40bd8f5d05324af231fc61b00e6133c2159467086e0fec2978bab2cde4622093cfdf1fb2133c093852f1d510d060a38e052496116423683350676586492e86df063a048402088d50c1e0d0402c442b899e406a1a0c27f01aa0aa438883850df20d6c7a58ddf1f890cf636f845900825004b71863f0ea619ac2fa842a86770824b118793049a490415782d51e220cec346918a867703440d080510b9207f487b916122f601ac1e084d31d124ea219ac1a1024211b422c924b04123f748c19175026e03ac29783352c461e4c12690fb22260abc16a806b019e46e426e9186866b492c0908fdd063a051c9ed8f6b1bbe09fc4759632824311b49258df92c360cec73f8021005203dc19a81211d4a03dc18682090082016405a833d24b90cd602096e1041204ec02c914d1d5a02d46f6884b24ba0cd433491c4824339fc07980e91bf20cec0d0961b063a11b422c84490412010409092930f120d048bb904d0b922b649ae816d1eba03546cb841d04690d0607481a1063a04843b887f901a203cc18680410412133c602861b086e14bc7568340980b49dc602928c9cff010473f8058a03710dc412852f22fd3c4678891109cff010410480b12dcd0d0607b833da34a08d219dd61b20760cec813926320350cee02096e1067a4a7c078833b068239fc0588434a077586c02096e1071640ec94f80f106760d0405880b72cba10d281dd61b00825b841048dc1203658646f6929f24ba0cd419485ef0162) (ReplayFast.packedGroup 6 0x21a491b83591db2464c59389672ad225da593d193164e25da7f6c60d272d3b661ac898893b71b34a1d93ff0e7d0d664ed86cd0dca219c8ca886f107221a491b86e306b20ba48c98fed05ee0baca868ed9220a41f4371966f2a5541f6ab48aca9fdb0ba48c98b57164f0bac36686e510e61f84434923725ce4ac49c3873f2a7e31ec082907c85d3276c36686e510de20e4371835905d20bdc7f6950d0dc6297459382e5220a441cb37c64d0ac13fb636686e510d248dcb3742e9963e1b8c4ed83590dc63fb42b082e918cd3fb636686e510de20e4a868c6f0cd221a491b8fec95330b9454c566faad22a5ab31ce992bb33a947b7917093b7598c4ed899f0d9a1b9443987e110d248dc636933705d64ac48c489e493b71b343728869106a4a8c4ed822712d9276eb3195d90d9a1b9443488352546089c43987e105d646244ed5663acde598c36686e510e61f84434923705d65a9cb85956925ce2b0ab53d66f2cc61b3437288730fc25a9c1e1838d18515a9eb3186cd0dca59bc43987e107060f24ae681c910f718d443d46758cea2a1ab37d6632cd2464c5ab566398da576636686e510d220d49518227163d52f615594bd055913fe60b84ff184d565e03093592662565aacec5c7270d3b1e7638988a9af4e5c79e8678a89b089c1128a5ca6eb332c2c38d0a944f16142c18a26a4432a5c6378dcb17f537be98b849f1bdd352666585831a0132266a48dfa936f0874205859085d34dd4174494f82fa37aa0aec94f136e513464440218042057271bd2d11c6d207e1c2881ea3bb1b3c8ee4c4181a2310215dc0d1057538d62f88e34a28b1ca4910502f837a40ba31ac029228917c62f8966e867301a431a40fb867203ea0b9c70b0e120ab40b982aa8f2f0d3c3cb545da8ba57625acc72516b1533e0d5959c823b033408e525b8c96496a760c2db1d8137960d28de48a6b069429a5275838a535a473d27511cd31062678c4085770694b31401780da005a103c2bb040d4ceea6793d0948b4cecb534591a2e21644a74494f9426253c0eb8a44ae1b13f48c749db93b6464c4f4570b96fa2c1c8c98b24ae1344c489c844b228d5c1e3338612aaa3260c2a48c22809b007c047804d29913376aa88cdcae0b134c8a656db8a9e1b8ca84964b102a5b6c291570384ce454c4375701881e2652b7fccb10a8a33e2b7eca290b0a33b2b7dc53d0bc6134ab7cc38f0b595bdea9c956104ca58166128581184d341eb028d06a74b19cc42a887f274a1a42512d6f71482160c51256f78b0a5bd62c58cd89b2f07aca0b80f32c912dce38486bf16e6365ab79c3991d15464e3399192ab3f26542a48cc0aa572d4c593911516fd539e387871105490bfe15082fe978709c410d4541978615045df502ba056162c2c28cc29a1334242c48a30a8d3277c2c58b3ca0e328cc2c58ccaa05754ac5114feda9ce55aa785c6731ab52e9e838906f1e1641ac836902b1fd905761c08029003651a4acf826f02ba03125c8cb91174d5736663858319f9529ea538d069f0757345174c4d9f0628c25a6cc4d133d1ba63748b4cade331941c68c20976b2f0c2c38bb4addf28dc2c58cceaddb2f0c2c489f0938b0e644e256eb976a162c4f856abad56341aa78d4f10549035e06b82a8955b2aa42c18aacadcf2cb42c18b32adc71e842f056e18d8e1c7ab6dc3951d155b66089800cad932f042c18bb4ad7f07ac04356bd8b062afab3cc389257d59be20d96b4ac3349dcb0c5655a9aa07b41c283eaac8f03f41a3404b808e012c0cd533f93be16245a6466384ca59e499f8662ac730c2479a51a98e5246a2b19c33b0af133266648d08a87350e42c7963888f31074286934b240611e2b0dc703257d119eae5961b08ce50a2b16c0f718f950a69ce870f2b96178ca1485e0ac374e7438795cb0bc6177c22991eea2f319a48bc55fb8186111a76dc6ad0d761acc35c86c31db603c409780bf038257eab0cc24f058e0a926d4c2c71b51146e05a80c30a3550a6a1491ee9eff371c7bf561387b61782afdc5f3049e18ca8fec71123f9574e6118541184d343e22c812126d126e6687854119f10ef61de8c6a83a725440e681d3137153c6a7882a8a67b3594a3e86189d9f38cc43987e110d21f141c78ecf267a378aa68d4d119e133262c38cc89c2f385c10255cd8b16331a10ac801042956c60f083e8ab0b02ccae94a7986120e94a7a867f292a29e26bec3af076203121a4c34506920ebc6be552f854a40cc154552b8b0628aaa84ccf92a0715244d354ff89c63afa8f1d19b23c6031270bce1726d553462a4899e9d374bcc74d8de2a98737841a654a984925052a53c587198d51ce1d680c4a8cf19e49cb804f2db5514e4e4858b1551513eb428c9a9fdf07ac39486c7201e178c1c584f71fde4e12a16c2db285950de65a8587193d336e3398cdaa85b0e2c9c253ff84ae56c29ebd66916a54ea61c4938f8122065a608cc110b0e30329c2c72903d618929abc17712e9454e3399152a61721fc74547a583d64a843d293fca01f403c9d5427b943a16146524217842e09ea89ed495069944b6419882f2c252dbe1758b6e83df02dc06081eea2570c14aff4f45a25a3d14250849d1e853d1689584ab1e8944b67a3913d094a44b2826d04d03314b9ea1d92b1043a4b060829240a51b0994338896f2952579293ecdc12129))) (q (ReplayFast.packedGroup 6 0x51168388d252ddd3d262bf95e90af5158e1f186c30ac617bc7a48387288a19a415282ad0eba022ca6fc6df2b86109c1fe83f929be512c9b78648a88b3d24a2281e700c151161c3943f2662066a7a4d4f30ac61b8c394947d2b963d242b091df854e178a185c30b23bd085e36f88eb04f21f3410b80c312d54d56a3e86169bdb1b7c18483a50cfe53d44758ded2cf54b4ea259667280a489c3194d8189fa33924f5c6c30c261acc38c456393d61b8c2b185150cb251f430a8d810c7e56fa957c3a5244d2c365869319068538de1728fda93d70f8c3718e3725424e141d5856127fa27ac8a24e378dc60f8ca3e8e3702264abc33487090e521b0c32c86150d721ab410b85611fbe026478d8fdaa55f1c5c39483a507d63d260f680609c6f51f47a4861887c70f8c5da83e32e820ba41c3872903d62f349598bc889ff108420c93a687c75d0436192af0cd20f8c17494452e9e46a42cc43e3ae9a5d0495783892c364d5433482e90dc638dc1f186cd0dce21a43e292d3020a2d8c0a184ff25ba353a27fc6e710de1d049ba8d4f0ce613fc34743e387120f8ca2ed3db055938de33494450712586cb65815b1c6e52fcae188d3067651729aac7030cd21b0c8ff82e8a55f5d3436692af2e525d3436692af2e820ba41c38acb2e922b1a71bc6350172056cad6875d084210649838e37148a566413881c5074e4d52ba7c6b30eba36f4b33574d8dd25d0417481eb0e522d4c1c392b316ad5d2e1208d1cae835bac17494690d9a0c0c3738869246e53cc39497410b1640acac18703258a2adaba0c2e929e61ca436686e710d248dc3619741070a19a4b2e902aae931ca4371867324ab0d5c92a57478c9a572a964c6cd259255a2ba2c6690d8639daba1c5b90d1d5d064ef89cd2ad227c2b9fc4f724a1091693b824509f113d62ee84f51c3d44f689e9360ae1b2aac55b89db158d45d663a8acb199e5c34658489f8dd6219c8ca886f0e8221a4423889f22e9569693b95a48c2b196430a573d8e5259729c8c1af27215cee2c589feae733134b77835f20e14f6633393d8ae6f3b9c6f093190182124c2be57359b0615dc33c57339c56086c19e57318a0e1322b5cce2b067902ee039806f016202ecb5c572fa2ae4cc29a2d3db028e0aa204cc099268a178ab17c04323b258bab96c55f12615c9e1759726a25b44b4951572b883625dab94cac10b0e2ada17fc04705fd0436086828eae4f0b945525725a62e4714a865705a336178a8abca4b22ae01628ebc2e523ad577e68486712acd536e28084c4a7b34f6430b54c7803a024a7c9d6411f254f661ff93d8a907157cb82473780fa1cdc3a8546d8bce1882910c6772bc945d69108c70913f30ccaf28a89158a227c565516f8d1e2f9e27b95de974727342c28abe971b2f9c5c68ba2837b02fc13b81bca2bb19dc62643bb86ea0eec0dec375037a480283acfd1204e04dc83a45a38b46339a8abc5130bc52fe623a84c8970b2e141cc839517f12e165c2838f17354556a6d915d22ae113c8aa515d889a11448ae4097a09a025c0599244a2db030ca634e8d9a9e332433d9374991f179c30f8e8d0bfd30ce8b6867329052ff67a991650956456a5f3cc45191e0e345f34b89971230ca5cfc01f005601d419e849486431b4c38f832111012e265cf839917122ff28b6d46d1a4118fe31f917522de113c8b6517588a211348ba57238ce6348ab50d6a1054931eeb918d14946b340c2c28a3498a331ec628838f072a2e1ab91c40f19995c86ad382e70a455c7e09d9010ae3b1c9437e565d8e061c624c6c1d313193c2e3388f0aa6534ca42bd512187c6592286fc65b21bd3afe381870900b6597475f50df8ac6437a7ead01722420c7c8634fd380f20a3a703ce071faa3f4a76dc5ef1db55c6e27e95eca1bf264c8a64e058e4e381286ed147226212ac7a550dba1ba436c22590deae33007c22142378c1a08da8f9d07f1e3e0a1485d4ebf89921252317c62f1d7d101620291f31d7d4c7698e92a2ae2f13942ef4db781ce36da56dc67315b5460e8c591170d1a460ab8acdc700c13a5e3cc825e9b5f0fbc1f48e97059236baa88d5110dcd5c4e51b85851a095c464e6858b156d306e60d858b14055c2e4ef858516955b6e506858518d1577e41a8847265a577c17d56a799fa1614517566f8612519473d4ae5a34e2b945d556599d4a45c4162970eac970564016558f9d4a4c249cb8679041601cc02783fb2b1e4e9c3d894baa9671434a5955f98cd6454aa95c2eb2afd4ffe1728288a5cf09bc8cd49b78bd248444db92a2a50f17ac33d94b0a4f3317c2c38c6aa3272cbc2a28b48a313303c2a28c229e931b8c32c4ed9a6b2370c1564b278b0e305a4edc67325a926762f49278931315d40df928692ef199c81b965891130e642d642e985d21b8c444964a92971b34957488b8b122672444c2e90d9a1b9c43391952db519d61758de285d30ba45e486750d9a1b9443987e105d20bac7a48d208ceb0ba46384393844e50ea0a0c10702810d66437879d05c6088c12f42e986b20ba45e6839185d634921accb9d05d30ba41ac898923261b3437288730fc2219c3df886f0e8221a491b839105d60f240be92b112ed0e464a5888b11124e1c4ed82eb2bf2171c0688393072219d434842e985d20d648c986cd0dca21cc3f082eb231228da1acc6cd0dca) (q (ReplayFast.packedGroup 6 0x4f741509018998b33144ca4d49a3964754a8b48a584620c9a122c2e92cd22d5c13393d7114a0e1443795f9048922961338867232a21bc3a08869108e20d43638d4906ba16346b385e9254619cca2b95eb1d16584434780d3036207fc2688cfb291622926b3c58d04ce21a491b8b53072629fa6a4c26710ce4654363858d158e296cb798a7494b7099c43488352916296a687c0d32381307e27b959a980b59fc4a64bebae0226425e1c38922f50c2e2fb830a96cb1ca4b0949a3816259524b5d2e91bd125a62378d0e83a70efc0e9490180e63732458c16d12d1189e0cf8d66872325aca34432792020c9c02b8d16864f189cb34832700ae529a193c6272cd222c40f58729064e0e1402b839092d7015cb348f82916322c4480d6690c4d22c602b8f82913f380cb3046278c4e2d5a391cf310b6118ce8bf82fa8c4f1ba4193946903d61ca41c28615a5662d4a300c6731809175e32d8e6a87234acc689432787220ebc1934391864e175caae83908baf298c2c6c26709ff089427ac86f0f3a2d92193c0571a2e0c9c02b8ac31f06099c43492372b9a5a1c6149051169d0f8e33b92d4864f015c04b832700ae0f8c1d7c3af15950f8e5be8beb12962bb21d7d66d16ad0c9e02b86c7064e0ebc1f1955d044a468c34d81eb070e099c43387bf0e521b8c57f835712da0fa41c5928f169112d6172828e87c7099c4349237178a55a45a743af95860e46b348a62864f3e0c122d66928d1025ea5396690dd1015e1c880970bde0c9c3ae86692ad6015c1f186c309ea0e241d796ff096a4624122858c89eb570c36f94bd0092537c21396a1054a0fe404282fd27be092c32443b18712586a1c8c0970bde0c9c3ae86692ad60f8c36f80570d861c1418483811b1e534c02482ab055a0b6c7b787050dbe0c246c786270092066ca224327812e0c9c326974700ae1b8c17b835b220e5c84371835b0c9a11b48a6432780ae025c37188b10dd621bc3a083e30d8617bc1ad8391064e45d41d884f4864f1c0c45886df06123fd419382492c7113d662b8a972e36317a233c58319810e46a9f934f0722352222ac0b71b8e25aa1ded6bd156d0ec61c88b53158e3b3c8c78c1f09fa304a1d7d4ed05d65112193c6eb10de53b4b7794450e820b9cb8641e59e7a58ca04bc09700ae0c9c1c486e303ca1cac4d1432783ca025c02b8087113e30cc6a79199077a0e3cae942198612530c1bb41e580ae1b8c0f28219102a55442919509048b19cc3014219812e08641c4929903ca0f8c184861508a908660f280570dc6205429195a72ba254220f2c09700ae0f8c36186e3075e0ec4334838903ca1d7435d86ad0be609141ad83270c6636ac095821883cb025c1d88389075e015c371846707c6108494c846f2cce38acb3386ad0cd21b0c1ad8327048a4b4c319812b03c9091612296188763015c44f83af812e015c1f186c30dc60e0c30083af0eba1ab41ad83271db637849ed8198875f025c1f1830900ae009423386010c2a19a493486c31c460e0c3418723004e13fc1d883af233624042eb85d308b213d2480c09707c6015c01284670c020e0c3918157032e021421080588e4719a41848421260e38ac1228bc28c030e0c18489010c6a3cd400e81151eb101fe066807e88cf015c39186e710ce465430084670b1a12d4b7f8e8b071e4622300c0970c020e2402b87230dce219c8ca8869108e0f8c18480250c2a119c2c696ff2b16550a233c0570dc6158423346158712056cad6837b0eba09c47a488d30675180602b87230dce21bc3a08601113e015c37187230dce21bc3a08601012e0f8c18483830c2a2402300c4b51866579430046158612056c79a95ad2b861852480d53f0dd6219c8ca8869108e550cac58d489163163425a96ff2ba218022b1d7170bc5119e32c833186b64532193c35b1201086691381e5a4be0a9204bc05729da5bbc8ae952a80af0f8c2b181e5070e015c2f797470c9a321cab586df2cce0864043809704720c2c94c84190d8639ec5b99306812f1c2420c86df0bde0e1c3619299175639ecb168b731c9a025c983973704920d3210cc6df0c9a07ac233405783ca015c4588563064e0f346dc86690d861e948d486b304310c9e0f280570cd20e1ca2e405787c622c41d5805705b60f441e982f901ce1b8cb7d8e2680af22c46dc83e3074a08e41d683ab071607942b186c32542466c80c941f065a0c9c198858f275654fc31a85a52e66015c06248b19bda0b6c71388b11029389e39186e510de1d0461986909bdb07949c28db9a6ea353c1af8cc89347586c2cc49018d721accaa741e5a9e65ce40f285ef0ac61934b3388152a125adc4d148b1abd63aa468e4455878e160cacf42198eba11acb3341e5ad9607920f8c64d2e7107962b183e30d8622c422a8669070a5d14152973d24d207941d59227043217cc75641e5870a1ca41f5805b03ca07b40f844558ac622c41f197390bde5d1c32686df1bda115423396af23de50540f281ed120236e481548b1916219a41c28dd1055922c62b181132e725d1c32692f1222e42e47ef8f6d050e3f6a313c58d2bd65bfa2b1c6e315ce1b8cba0856305b65d3433494bf241a5d2433483870d8607ac8d4973d1c4e189c02d88b10dc15d362b182db2e92158c37197411b6e1ca40f585610bc55d269ba8d251a9d5d062b196cb85b6) (ReplayFast.packedGroup 6 0x95c86c86370c4a458423193ec8c6f45a4a3b813b0666409a312d3db1ea636cc93291650c6e456a0ebd3db1ea6043c0e4897f01be41d47e8806100b204f40bd8d55003645a46d9931922ca45ac6f085c1032628b2087c6250dee0724645862524ca1bc437b810f27b607242ac8ff3070e0d440eb8059016202d450494b72c1621e473d80272da528269ed81c9032637840e4907483af0e1c1c4871727b60724020803f0c32064c6f081d7047d23567d281371ff9189608793db0392189494f90808c4b189436e810f27b6072446a90290df123560e4810f0c4a02c405b93db01c2282405980b524661bd4a8d91550ca223547f9cff3033523560e483892e0a08c478b81d791aa075c854d44d164a088c54f4f17a15a42ac78b90a90fce42ba8aad3db03924cc4840d3df1ef5282636e908114121be2840d3db20531c448408ff3832e287e079960a8c4b043c9ed81c9143e25fc1a887270c49287e0e48f7b1d6a064a087c10f0392287c37b855919174cc4030805f0166006c0979074943f043c3928a1f0df21b7481284811ef600fc8ab4a1f821e1c940e491de847b42bc09e8f98821f043c1a78113047a043c1a7811303921bdc2409074847f3e6409b8ff2847b12047bd410f86a21b7411e803f253e07e408780b5004e03d4b69423d847a0d440e993db1ef60ccc4a882a72a3608fc7e78fcd001a3f242e487e708a23f2c2328a1e847f04f47a890d700a608fc018817b00ce04f48b1915909562e4c3a587470a6a459c62c846517d931663f4915922aa40a48af4951a2d204f47e8423d86a2074c9ed81c90dee36cc93281131fa23d4c8b2915b17fa41d4018806726e20ccc3a5874721b2014c11f823d0a6a45ac98c802901d2302c39983f322c1074e4a881d3039e322a50fcc59143d4096030805f266202cc00d81351ef73dec09b813b1f9d3dee7bd813d204951de8b4813d02763f443ec902692d325a496b54758e221c3c17b8987275a0aaa82ec64f0dee018488580dd027a4172a35c64b2ccd518e5618223169d4bae037807509893a6e1758e9aa0c74bacb3850618cce518a82fc2571b864402805c7291c5d1f5ea8687d7256140260e887f10e9236ec112863aa00f1d9c3f7853309b65b5c9ea4481826204cc00d848092af0b9417589569e130bac1728a969dc73c24804900b1dc61f9c8034f098276418c784905f0fce418254cc2eb153151a6171956ca6fb030c9be546180c20a9c06e9626a8bf588ca0882a2a71b4e349b054458cee41e2a13c2c90c1d4f8e03080e12ac506f60de81652a9531660e781cd18b13e2e2228443016e3e2a7b6c6dd2e3906d60da8f6ca7bf37840c951bf8e2242040cc81b32c0d3f0e8df8fc2a687430c26d90caa5e33efc7dd844b1f794b5698a867713414b4e32586faa55f360c98452698a7a1e94269522584e20c2a90cc38b00b543ae1c490eaa41b19a4a5e4319a44a0c628bad405005a08b471a4e25870a38941f290df075645d22f9c6690be608ac30b40d781ae53c28ead3590985471638191728a3f163c28f51c1ac8e1afa8cdc6dd0e4a1bea8c7cbed1376110c2018578a313471433046639c6621a442387c50cc518e624686388cc751ac339858f0cc51e56184879506ed39e63338e78a303106c2118e7a9abb19dc6ae46398a4a460431c8578a2ff089c1128a5e983f1664ad78ff72ac219ac0488227183e4c7a710c5e90ce654123a2ce210e8a523a8bdd1711d4a102c1628d83272d45d604480c494db089c5364ed79dae2b028b7c225044e298a8aec227044a299a10ac6dd0d8208541a14fad801a59041438fac92ab08941138954a22f3b9c90c812e8f2f0c241d2879729e932ee3398cbaa1bf0aa4156820b255d42e61c3834310be0f94a25818705513fbe387871707dd3db66f09328875b0e1c1d695b09e931b7436086b90d7a3fd2448c8af1122131a6abcd570b0e33aa79ac67316a53cc6039806f0551107e07084c8866b023c20f83349db7489ca2583449da319cc8b74ecfa46e1f146a44ead829a0ba2713c08d28c10ebe04883891d320ebc0cb4ded811a517a6f4c0911b5f0e249ee4d6782ae48025f3d4b518d1143e287923e95b719cc7458adb17ce21fa2b3d4c524890ebe0798c7c829b09141c38d670ace4a640f381e1075e19ac048814d0dc617ec1ab90df1bd221a46d782f12e62107c02c4dafa53202442fd93091d4a098410e940b1b72082c3a7802d0332107c0a189711cbe36ba6f4c2670dce1b345e64daf906a1f149518b531c2a30aa2b3c2451ace0ebc04896490ace056c048866b1d3259240798a5ba96e31f4a644567848a359c1d780910cd63a64b2480f3070e159a2c6d32f002a4dcc33c4567a7ba045400e94bc875f053412280870ace36bc1d7858d14b6222453a4daf8dc6574cad485412b460c1caff44898d5651d20a6c245254207ac3948d67029a024433596491b5e06fc6f493430912509c17885009bd307ac0489649037e19ac95096a50aea4c249c282cf29b536be0f58e99283e4f8c9fe414d848a053429e8daf2cda3fbc5654daf8a7a3fbc5ab414d848a07ac39483870dc605346d74dcd870e07ac6d7c3571b5d359e193821d1ace3734aaa95a29b9b1bac4349237064e08746e688351da137363748d67848a17ec45283270dc6359a6dcc02b28ed359e0f5838706ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c8d683b1273e56ec0148115822a413207bc0bd166205cc2b385f101ed05ce33c80e51bd903deb618173017a2cc407b84988acf02f432894931fda57620b9c0bd03ae576207bc0bd166216a43d840bd81220e2405e861902e608b4115860d29d24e5c27089eb03ce0784a6a80c5261209bc2b3819901ee00a408a40f78712024405e8173045a08ac30c860d29d24e5c27089eb03c2535498481e7018a09bc2b3819903d600b44b880f72651159e2b390832c9527ae6f48172875f1c14a4e924682e7024475281731d320e249c780f3012219a41d78a5b0be6056c9064173871219a436183db0d6a1aac35986b702e6137c75e802718fa066230cc0bd01220e2433494050be245d4790801b277a18644f593a707aa0eba05ec075016202f49508dec9e4317c41c49175038e3a64079938e9bdb19e4a74841d0a392eb610e87e12581150e2a1810523961ecc91b92df0fb645dc5d6454381220e2474c81990392150a10fc38f0122087c3ed92370f8a472ca529516843f46446f181c905b64e3c7528143043d141e33585071bda535a78bc5070cf112d6ab482230f721e4425a4ee58da219ccab94ebd8d86185c38486be9ce34cdc75696289cb31a2c0304dbb8c5a0b5492e4b45968a088c55d4c8b8aea56aa32bcfad1f25156e4c9855b0cad31662b794ce97fb005427985e0979f429c88482871e992dee1188a6f1c252bae025822e94df2bac5bd822714dd2bae5bd8aea974b007c382935900ba02dc07092531d7d2a7e371972b00ad28260e291c892a31b6cac4450184de09c4add850129ad235610e897690fb047c947921f0f82163c3ee8e7090b31bf4ac491fc8fdb1b6c96947af8606090443e95688ea317bc32586db2af6216406182d5087e5212378c21d064d1a4e17282412ce655a2322c2e3051118de3618e228c4b0c24ad282188c17089c74d4605908e2154af345419daa43da214c2e50511104e36f85ef0be25ad4211957b2bae10a21bec693093e197a19bc2272b6a1eb490d88372b061a6ca0c432b85d654b2159d70700ad0a26111823f85121ebc828423d85d60b9454f41fd886a58920ebc22d045600b208ec3510dba0d6a087c541179503f6acc837c81e3015403684d5255901ee9ed810f0c4a075c08e82b3065608f423b876d00be02cc00d8337026e01ec0978ee480f70474087862503ae0acc195823d08ee017c00d876d016604bc08781d7023a0acc1958625047a1db4059847700be006c19b8137082600bc15380f101fa322c11f9021204601ec25581fc88270b0409788d504ae08fa19bc11d27b6043c31281d705660cac11e847700be00bc00d876d01660a9c07882db01fa00347cc8fc91f9a0a1c2558dbb03fa3f2c1608a09025e23520fec44b03f908f67bd823d0666095c378432b856604741538625021e4f6c020920500b23dec05980b7066e3afc19586a70d723b9a195c2b3023a48149ed82a70082016405b8ebf0c4a043c7bd8337065602cc09780271bb21afc302940a8567047415380f10c4a043c07e93db266200fc94f847708ca02d41598f1706b6045401380f31bea502ca7a83850c1609f49a242b3a662075c12b811d08ca11dc22482a701e2075c312810f01fa4f6c15984130c8a1d4425586368ea343548b183330276408a322d15921a204ec199901e8c6f00cc9e3875103fa203c6209158882719148d842b3a1a6457c199813b204107f63a587e9254e0fcc0e884130c3649ba08ec0f103ae189408793db22b63d4c31b9331253e03848b282b30fda42c40fe90d9050e118c1999161204e0b7c08e42b3a7b603c431b929f01c22ff48b293311ea6456c0eb812121b2014c159895122c2118c7d24951806a133c43a8a1f209518de078915b27b63d4c01a81d70c4a043c0e4895120ea36cc199916517fa436402982b30fda35942318de122c23af482540f1a4ca51f4237895128fa11bc925916501e251f423781d70c6e1fb612b90b08c6f043ca3e846f24ca07f631b90d881e34f6c925804300b202dc75f80b128fa1164237926503ae189408781212c5a436415991611cfa45a40fe902706560cdc07883ff2461075e3f68ba50086016406f81d6974b1fb45d2897f01be018402c8bcf18b211d44a84c59a2c604f47e64bcf979e00bc9ed895108ca31640068fcb0fce3f3a62cc4f7027a3d442558c590e964dc25e7d159027a3f225d2c7ed03af075c885813d10f23eca3f6c7ed2d9a4cc4030805f1f6602cc00d8137025e40123f6cdb308ee45942318477089249946d993db01a2456c8b0910d1ea62ff41f9897f1fa205ec3f64a518e1e1322322c3331e41189608780fd06ad075e885813b2009043e0e481d70c8a2e94312806100be02cc9d940fd821e03f40ebc1d7224604f443c8fb881fb043c07e8645a662189623b912481fb043c31280e101be072405980b51cb21b045d28481025e009c1868bcf01fa093c9d895488c4b043c02c803f1f7204f4891876d2249075eb8f9122821f1b049ed810f0c361b6c0eb80410242359402c864f016e038475f8fa508c645849b486450c4a1ae413f8a509f4b45a409e813b1fa221e48134c8ba03e04dc7e441d7821e075c32786f7204a4cc40308f7b01be0ccc3788a09027a417412b90ae94133ecc12b8f988de3435c09e8fa483af043c30d93db1ea642c40eb910d050e) (q (ReplayFast.packedGroup 6 0xc4c2cac4272996022c72b888a86271ac435e87030d820fec2ca831286770a34a5385f30a0202e436086dd10b2263419d86bb061a222c37989710dd11bce38185012cf219a49e086111d1a1a0c32886f50de656fc28a9149226611448a74971817217cc01685011a9e0e240f2930707f2163c4b8821d0c1a4bcc3d9919526f247bc66449718cd23b64309488b8712022c116920c86771b0436e88590be60e2419d815912e2222cb5c45f38be6501432895c292e308ac11696b886771b741c486c1067608ac6e995ad06790cee36086dd10b219a438189712902363c3289405067657f24b8c389003a222e045920c90b30e240ad8309240218d4ad682712d7208b4469875c851b353c42c89930b1e1ba44b8888b051a2fea445c22725e61ee4635874111150a3628087b10712056c14686e092e3140411389710c162634102838b2c3e4dd24c9cd4f0dd2089c4b8962126e926365938c2692e3089c5b548599a9e2ed442c86e892b32bec93c488b8b0e16e47168c5e90b3089c19592788e770e641ca8bfa8d6f1404048838902aa4e3c0cc85a90f6231f2146cb310519163628085992a722f9c07b83891a0e3fdc2c686b707160e54a9d830906ea558413080ad109220dca4595ae8d6f3fdc280859901ee341c1c480910cd6558498f915309ee1f7cacd83c3043a483a2c6cbe72a7214042cc8ff72c0a0e3c07b8d070712024433595610ce6159c13082ab043a29ea2b3c5e928b61a643e445098a120b2c2c645099d4a499c984408d811a108c26345018a022164ab745018a121404b5582450e7654cc38194f32ace159cb5691731dae1ad683195f08acf1404b5586b72acd140635a94f30cce1b0c2b3873b0e4e4cccb5895330e06046428091731dae55bc28496ed2ace1cf43e3921b2ad1159eab7856710b319ccab34567a9e6199cab785092dda2164a99956711164cfc9558267043a21a430b88470d7217bc2b38d08911754cca79956f0a125bb444583992d620e2c369841b084629148eb8ed691171424b76956f0da62164745956690b31424b76888110d6595a35ac5090d6a0ba439d46b58d6a5ab23bbc2e72a591ad628496ed267e55bc1ca94f30cce0cac4c7821d2c4a34222b3d4392b7114262b3873b10b2159c39d85090d6a5aaa284c6df0ace1cec28494f32a661b0c33396c3292e17bcab7877705ca3b5ca2c966f067a17cc1158ed928092166ab78d0906be559a3bbd5eb2acd1ad6b34933e8acf159c96d86b52ade5ab43bb96aa8f6b08c417b90948acf1ad4b5586c10a1254cc38194f30ace1bd41a787192d5a19acab38ed70f6a19ccab7456790b21ad4b55888b0f2e159c99f488b9dae0b9435a96ab044a0bdc118908a90b31ad4b5595330e0653cc8b996ad2ade1ddeab386730d6f29ec113933e8d6b54cc381850929e6199cab781192d5a5b0c35a85f10eee34244c7838b2aa64cfc18483770d6e05848ba8ed68eef199c36e86c10e064f04a4b85ef0846460435f833d15c644ba35ac6c12a661c0c28494f30cce1c64ab781192d5a1b7432586f30dea34244c7838b2aa60c2442c941a8a134cfc28482eb0d6914263bb8ed707025ac435a85090fc2378cab745098a122174aef86908eef142468486b70d691c1e11182e30e0d1ade11182e30d6e1c1e42b879b04bd1ade7b595668d6b1424b56838506fe1404b5883051dae3424ac187b9107a372cab345098a125ab41c2837f0a0255bcb588ed70ace5aac842873b0c33088c9824567ad620c1476b95ff2acd1426ab385670e221c5ca9985091dae4cfc1c096b1060a53cca3286df0e2a542cb5594970bde1fb4b12864b28b255ec194822b2d860cf22b3c5091dae4cfc1c096b129e61cecb3496ab2ace525c4c996f92add142699f85092d56159c5168ed50fb621549664567a67e088c13f83bf0462044c0f996c711151426171827f29e6525c20995670c96264c39d8d252add14061c3933e89331b6c2b043b18db61be2154c991143a041c59741d38cd24cf208ac1d31319022635994590cd20224308841d26b21c2c02e96cf016a256415440898cd202241d8860d053204521d8c70b0d6e1acc35586b50cd23af420e8ed881131acca2c870b01ee19a404482ab233e370c3bb40898cd2183408a86b328b2022402c41738c6227ba08ac805099103de3618389012202f407b8e99271e03cc08a92a9235a0ec473c921709be02fc0608ebf04fa4aba08ac0f71d320e249c780f3022a1d3c8b84115822a1c1c07b8e9907124e3c079807101221b0c0b981d70836420ca74934706e652748de417381ee3a641c4938f01e601c405e8ea5093256ec715875d083600b4138817289333a94162838901ee4e3c08a8707017a1b0c0ad97352e1d045607b8e9907124e3c07980710d5a04547528e351b861d7223fc67908fe15e20b9c9872489045608a80f71d320e249c780f300e202440eb841b210653a40b9949d248905ce07b8e9907124e3c079807103ae17c437680912106045405e81530a021caa08ac6ad28b21ac407b8e9907124e3c0798071017a02448b893090456075c4c394d72106360ca13924481ef02441c486690d8603dc0b9802b0052007c84194d70bb21c1408a417381ee02441c486690d8605cc28485d925fa48520b9c0f728a252cc0f4805c81ef02f4598817301220e2436180f70e56) (ReplayFast.packedGroup 6 0x11fc24596b282b302443358387075a056417894d5091611fc9944159a1be0f9a025c0b90a02050c04b96870e0603941b280910cd602f41c3965d067606d435c86bb0d5a59648f88edb26120bc489083db08fe05640258ae50bf106d6280809706ca0394335809102861c0c1c3965d067602e4b438509017a0c4c0da80c30182122c78b855b11221b7c20641b58a02025c1b280e50cd602440a18703070e597419d82cd063206d219dc3d707c243aa0dac0b90cd60e1c0da938f1c4a0554a6a41b5ad0e1c0c0f083cb07b606d485c9328863319ac1c3965d0e0602442bb938f03320f2c1f0931310010b3605c836501ca025c28082cd0d5e1af429383191d4a0ceca6a431981ca0d9428094e90e06025c8da820b0676535498442cd8af22f742d841438286025c28080e506ca02f41898681029a341a0a1c0970a0203941b280bd0626050c68b814d1a45050e05c8313012e0f140a68bcb0da6347c18c8c2d07321444166814325ba1f2c2c6c8851d15144618984d286330c4c280815b09a60b361898bcb0172140407283650122025c1c3938f103e066408287d3059a0ffc17893091d4a0984137821d185a2d5418c965a87ff21b46f38678878b025c28080e506ca02f418983871a2a2f143638b4d0dca21a443387c5232a0f14614815b271e039428083651cbe056c04b838703ce1f4c166858f24560e2c1bc90fb04de21b2166c0970a0207840f3870301ca0d9433583130af615f435391ab0916157c1ed83cb07c2031473f82cd26110f16381866b070e0e643e7858f2cb64b74130814326124e3c2bd86a707b50d961898acb1592099c433919510de1d045608ac70ce65d0cac6432b8e4e1954ad043138626039404b87270d8214041c395390e061fcc56192c715122b1c531830522de4dfa189c50101ca025c8e280bd183e341a072c0972e520cac5da85990e0614041c380e50e4e4afca53831326e90cae2cc87030a020e1c0728727257e529c9ba8797131a551c37440e5ab9e0e34434923701ca263437486f125e503962cc85012d0e05345da94a700ae087495586e8812f1404072832b2b9e16641b2838d10ce465404b82051a9e0e2c9ba86c71d15025e195898d01ca0cac1c6809710d10e36ae786e70dd61b2c662858719dd0d9e0cc82612971025e91b95cf0dd24bcc10e8057012d0d9619580e505d2573a195c0e5065614041c483ff06ce1a04639838d17962d541b28c2d02b6397c2c68d1e871b03941b3832b18e60ffc5aa83c5185a0c141ff822726fe347a1b3c36701ca0cac1ff838d043a5554ad18842871b0ffc1c69669163d0e362808ea505b614421b3c0e506560ffc1b38ead0a0231cc5e5838d179631cc34083ff0a020e240ad8e5f16aa354c2c6d38f020a4adc0e492b1043a48dc75287db29590d9e072832b07fe0d9c639858d18860f145aa458d9a4631cc2808389043e2d521b3c0e5065616341b3850107fe19ac1c48c752e0632322c6c3ff0cd61404184872b235e164c28083891fee5c0cab04543acd256ba1b3c0e506560ffc1b3966916210d9e195850106ce26e42a18b7686cf0e24133839b071e21a443981c90f8a1f849c783c305b6050c1b393088a870c1437589bd29222eb443943ff8a0203dc1ff8c6c8a2314442e385c317011446a0385c527890ffe28080f71a2a0bac68995eb1a2d0da68e587b325be0c141c491711d4a098416d836928f2050c0e4938e878b573c34085010712056c72f8205271e04141c581c9078a1f6c91b822706350e366168b5506cb0e342a1433b8a021adca74432b81ca2b24280808715122a5c565838f233219cc563428d860a0e3c367867b0bd6495c3e4887f0f8a218495d85210ec107de43f81c91d9d03960728a9714c61404b948087151207dc10e916f1586199cb128ac5291a2b2a0fbc501010e2a2474d8aca81cb163438186c10a020e2414680f7017203940ad8e5f07fe4e3c36e83092bb248046dc940b1ba6240491840e58b1a140414680b90cd603dc1c4833b1b72502c195802d1ba6389c025815501ca07da195c501051a03dc05c833b1b72087419587030d82082c1078209041a4c2416d937d130e497c28493b718660d9436e911706990d965e2892117910cee048866b07120cea195c501051a02e4048866b07120c741ff832b0677598c5db94bc86570c7428080b907fe0cec5c680f7071208746dc940b065614440168dd30096050c0e483650f8e486c9148c6d07262c8a288c50101720c741ff833b043a0cac5c6866b01ee082c98482db0a2231b463a8c8d0da62b6a288c51116ae2d4c4098b7086572c445fd832b18890ffe07b838902b64e3caec938d1b72374cacc433b863a1404628833b16ae31d42a18c2e87fb089c195433b8da60ff418e8c510cd60cec56d8c7086770ff418e833a87fb140407b838918da345c614821f169d0cee175850118a24c0c3ed87df106a1d0419d86950bd216e457d8d20867717fc2fe821d22f50c4eb0786e8851b14046a7828d294e19a419d8bb506264f04664824127ea0e2c39d90fb26ea11ecb92431386762ed414694a70be61c0c28096791a9e02e436083130de64c1c2ca801f07fa0ffc1fd81e50dda1b6c37792750afe3ad412896748de71bcc28043139a9e0cec5da850106261bce3d8858f12b10c4e19d828d294e17cc28080b9260e))) (q (ReplayFast.packedGroup 6 0x4dc47d180c7016601f411b816d02e215940fccd9f207d04a606e905701aa3c7c07090c7018e12ac01a8c411016202495387e90e925594a9a807d1ff63e8c0b681f88007036409490c301aa3c7c9328003218109e623b90cc8007038486384ab0005044601f81108007037482b80e1218e133c04f80c7016656143d085b50aca14144049291275e1d2411b939526e2000c8628fa30aea03cc98d903f1fce052a11bc0c701664dc403e9395046d04a606c80b71c36387486684610c5e2fb206cc0d92196038486385c10655036686580d92186035478f832b00ce015407090c709a2027c06380b7025214d440385050936128425582f3218904a613c80e1218e134404f80df217a0ad415890bf21760d8c4058809254e4ebc3a48129218a0fdc25095591bb6120c299903f0aca3fec1b892608253038486380c7016a0eb49e3907f041638449b7827f06e204a404043ad893612acb4783fb21810d8e04f80e1218e031c05b8e1b0a0a126c25090cd06c643121c6c68d219d0d8e9a0968f05b218a45cf42f3ab22430206cd0cb05e60364862836306d504a60b8903e81b3038486384d101b220249d7874902520dae06f90bc8253038486382b5056242fc85d80d51e3e04a434490c082534fdc5c985650ade05b4817903e81b3027c07090c7018e1414250849d1e3e430406c90bd056e04a2179c2f306cb035478f436381c2431c34690cf0c56433219dcdf321910bce179832b81ba415a094d0cf02524332179c06701c2431c86584d1013e02d417985350002037c85e8319218a01fc13f8287050641fc70890ba863322bc189c46521990bce04f80e1218e031c40385050956128486090c508b222ba166c0511ff508de7d180f32189027e86682370892027c13cd0cf01c2431c06f824b8d1a42f211bc44901c2431c861844b28fa4302117c09f219903ce0b68171207e03cc1b541e78f863fea0dad03f02b337847fd41559b46368438c41438bd2024498f84f70e8903969278df50a51023617187070d21012e046804b04fe140404381430a02012c13f8087011a03945fd815505c619cc3488707162103960ac822f036a03920acc04b02b20e3c8c28b5282b3012c171850104fe021c025826503ce19cc1c781590d32561a117c08d18e1079e04681438096348463a8b570c8a30ba08cc223210d03960468b1e81730e0c184815b040a48041c5826128d1025e36b83950cee561a046c08d00960394371827f0a02021c1c6898d10d248dc82886e8811b02340728501009609fc043823904ce21a491b81432d6e2d4a046c0e502321404025827f010e1b8ca4b808d16ae34d43758869246e088c696408d81ca099c4378741059a025c08c82790a021c0ca4b808d0916012c13f85ef0d861b7c1c388af0172470c324822f15d6092c6e981e7112502e633795f0811b012c13f8501249e17bca4b86670d861b7c05c8703011a39ec1178bab041244bc11b84c11efe53fc8e142cd8a02025c38181190bde525c33386c304f21b7c05c804b04fe021c30b84232302085e19e8217061509e6072814d05e60b345e282791a2d0b3607281190a02025c025827f010e1b8ca4b8313059a2e1c57f91e70cc62f32166c04b01ca252c166431385e603940aa8d21254a2f22179c0e5029a046402582f3292e0c4c5a98bc90a964b22189c119292e012c07286e30ce62d5c69a92c917990bce68b86731a250b36280804b04fe021c5ab8b1107320c1c5a9826502b109e6280804b04fe021c614839901ca5b8443f8d130f8a1cf211ccd172cd22d5a0a1c04b2cd2414461441199866039402595f110ae21ac08c94fb1a39046607295b7009503960728b5501ca1ba42808387012e1c0c08c8667028603940258b53017a2d3a0a1c0e50a02012c13f80871621039604b87030a020e1c025827f01ca1b0c0a182390e4e1fcc043898c8473012c13f8501010e30b20a1c0e50286347c0dac4290095050e28080970e061b0c1c3804b0e4e1fcc214937481cb03940a141598ce60d8c3e487cb0d2e16320a1c5011a26012c13f8087085230a2072c501070e025c38180e50232012c13f8087185a44ac68f40e5809608a413f850101ca021c61694f71a3d0396280804b04fe021c38780e50286056402582292c1e0b94b048b8682b32f2402582292ad20b945d44143809608a41a78ed510aa050c3dc8831254634646859243289232b20aac501009609fc0438c2a82871404025827f010e0e1c97983150d3234b49d28c2a81cb1404025827f010e1c3c114861b1d1e20cc41d882f0f7a03940a1832b02b20554919847725b50566ab4804a82ab012c6e58b868287012c114834f25e653e45c340e5809603941a7921c81cb14040258229070e4bbc690409781ca56bc025827f0a02088c7fb809702861a0204bc04b04fe055411885990a02025c6b24155ab5e012c1118501070e09fc0aa86810232021cb7b8dff1ada08e413c80c324290556ad7804b044609fc2808ff702874c14043960481cb166402585010cce1cd4ab08d072c0a02f617282252c11025e39386511369012e189804b0d02025c28080e506ca02f42a18d06809714040a180972d0e03941b280910cd602f41c380b900961a9c38686a90d4205640aa93091d4a437c875944b2816078499c4155812219ac1c382f305e20f749c793dd02aa) (q (ReplayFast.packedGroup 6 0xbac1b790bd219a30e486142d7800a3c7c0a790c7007a43242de84d100ea000c7d18035000205b46e8849b096e430401c845105ae141440592a725261fa440d93f127e6104420a855721863fec1f8824509d2373c8168e7b06910b5e0a790c7219205b40018fa30b7a134401a80d120ae0d947fd852d0b0a4e420a7c0051e3e000427084b3029e05b416b414f8002001478f84b309c20b5c0028f1f029e432c25984e12192061c82b8493014716fc01a83f107f6100486090c3089a14ac051414f8aea22da04fc789029d0016002809f06d50dbe9f991f727e10dae0018fa3030206d21b2d54d23ca394c8ed43638b7a431401a84e9218614ac2aa436188024d2486642f984fe41fc14390bd00ee47cc162800105f106d686681b5000236f219dcca308de4332195c44f0766430a0dad0c700063e8c018803521822e4c3a587630216000c7d180eb01da06d2179c4b105b90b860018fa329ca1da43a484a726e10b3624d84b109660b348608f1f0e961d343a4806701924a4c3c582f3207e46dc17042f380063e8c01a80ed26ba160431342e185c206fc2ba85aa85c3430c02a80031f4600d400090cb268606940ac92e1246a0abc7fd81bb25390b76270800108e6146216bc095003e124a166c0031f46126c25993711e3d053e000929d09c2000c7d1877b0fa2053c85e93ad05920d820a7c0031f4603b40cf877b02961594000929d059a433c0a792032185053e0cf806900aa13740a742cd806a0b2c16b90bd019e42fa15dc3fb008611a49e6428380063fec7d180ed006a492c86091cf0ebe1d9cb2991b72185033e06793d283cf4fc4aed91ce82b314cc0ac4103a19a079c4fe90c707f203bc45790c5050655e4867924d087e13bc06180011c36387434690bd0576040c21280570c96168a081c10311210aee25f8b6505f90a0e24d84a1084e012478f41e783ce08de000846300c108369ac8f1e83f315d42d941e7a182431c8648451006a0c4c4c841dd80025ba206cc49b096e0364282417183423b3429780130f09058e22c8bba8293492c8604129a496431a091c4e32619044615780c480271fbc3b384330026048a07fc759098500d601a90c701f7027c00240f5a18e03ce9ac809f88ea433201ad3db0069020623590cc806b00d4860800111b500d678f90cd0002018423b846521921f9c86140338002353493290c1207e3e8c0b7931921960014224847308c6431c9a180d10b8201fc003d3db1e3d0016000806080074a7c000c365000a432c06e905701c2431c2e084d1013e031c03380070a0a2024403880d0e921e2c00182bb00fa0004019853520fe051c85e82dd0101000e01a8fa301ba415c00180b302da05c40fc400781c2431c2558007218100d607090c7000a432c06e90570b82134404f80c7006205ec03f90c1000e468403e40078006038486380b7093612849a890c48007001400186bd0aca15ec1b28003000e05b407f80b302c6037482b817b1f4600fc83d40078656035478f80e1218e001486584d10006027c06385c1034a00d485f80fb1ff601fc86080f30b3a20ac41692930f1a53940ed8fa30276001c86440f3800a432c05b85330a5a0cec861407f895646845c94035800a432c07090c7006a0aec1e0836a806b001486581a501c2431c2e084d10f0a209c2cf871b1b8e433a002c03501ba415c00180d51e3e00140b8817b207e3e8c07f8110800b001486080e1218e035478f80350006037482b81e717261d1c0a2807f01f60dbc3d08ffb1e2240fa03fc0e1218e035478f800521822e4c3a6878b01be42f401a800301ba415c0f386bb0d62031c0598e1b1c3a42fc1f283c1141e07647738b0d1ff6047c4f64035800a430400180dd20ae079c04f80e1218e031c0b6807f207e037c06a90bd1e3e598401a84ab172648fc3a6878b0d1a433c81a90bf07ca0f0415a88ed03ba315443a85c9099e432423190c280ff05b400290c10006037482b81e70d761ac407090c7018e02cc70d8e1d01be035485e8f1f006a12ac5c980f30e9a1e2c34690cf206a42fc1e082b503ba13ec77382cd0ad1001e2369330800b001493290c8800b035478f80df217a000c06e905703ce027c07090c7018e02cc2e480f502da05c4003903f218a03ccb6a84cd00fe0d741b98001000a33ec85d40f58292035478f800301ba415c0f380e1218e2b643c6880f025203d41fc83fb218643142508c4082530384863814901ba415c00181e715b21e1c3a485c901aa3c7c06f90bd018e371403e812909420fec86241e78346068485f80fb1ff503d606a8f1f00061ac435e80b11c363874019803120fe3e8c07a94d88293037482b80030d761ac40598e1b1c3a04ec7738ffa800f05ec0034129800602d4058827f050e0a0c83f90bb041a013cacc827481e7000c35d86b10d7a02d470d827f050625ac85d40ef88ae433206cc4cd2189001e0798fa28007038486380032186037c85e868d219e0524866400381aa3c7c03380dd20ae037c85e80032192036407090c7018e04a486080070936128486283fb2c86322c2b2903f02e2067c0f3814b01d203bc98c8ffa83cf133c02a85c90efa05145dc878505c20772003c0e1218e133c06e905701aa3c7c00190c901b2027c0598c411016202495393af0e924dc47d18237000e10cc29781e6846f035478f80dd20ae) (ReplayFast.packedGroup 6 0x3e48648005218a01b40018fa3006a000495692e10ff61fa43a48785019e3c7c037803d01ea05b40b78095207e126c0df80c5059642f41e081df0b6a172402e90c711c611a48619535218103d60d18005218a01b497087490ff61e140678f1f006a2b6407a40cf8346000c7d1803502f6027c6ee80cf03b209fc85e83bf1ad500460b58f1f013e000c7d180c90022430408890bf0586068c8658005218a01b4aab90c300aa4b848668749100a0be46ee416b8022430407c90cb0002386c70e816b0892053c86384e5135a4efc25d819e82d700448608111217e0b0c07c90c92196000470d8e1d02c6430c02a816b218e13944d693bf097611a40cfc3890efe173c28b416b83460014862806d006a000406885c92ca22a1c40780d982da03646f84011800a43140018fa3006a0044028800900aa3fec86181751e3e05ac085849d218e067622f89068217001486283f500063e8c01c803508221f943f587e30eca120c085856502da05bca4a903e82eb12945f24011800a43140368111217e068c16180031f4600440b58f1f01921294b4192e082d711249ac4011822242fc00880f381a2032486380f31e3d004600290c500da068c16183f500063e8c01c8035255a4b846fe87630fd24b0c3c284110936129478f803d1ba250fc0b6827f019e473c85e801124b209ac85d411180063e8c0ba90c1219600148628035000204448678c0718963c7c03884a517ca03b481f411180063e8c0ba90c10072432c0e28001022213948e490bb0392001486282bd02d627ec038806f207e064c6008f1f110e129443a416b800a431485d865d2182000485e90cd08ea201483f8ebb0f4e05ac9e184ca82eb492c088c09f1e3e03e486490c72196001486280031f4605d4861819f21821274088819c833f4334237812c833b1274a9a4175800201bc62590cf038a13bc06282c90495053e864844908a2113c8608bbb218503e613c80f9025b027c10640f9a19609e4000834a813f000c7d1817b0369001e064820c800b027c78f800720ae000c7d1817b036a001416682dc813f027c18c90c2813f001c82b80f90966431c0018fa3006a05d481f8069033e05bc0ce809f025a053c03a8001055e03140e290bf057e0ad485e8293298e09da04fc0031f46001c82b8175207e05bc0cf8069025a053c07c84b3218e027c03a803500024e5c0ca8383033a0abc06281c5217e0b0c15f87cd219d0676267805501a2171c5434175829e04b40df81f8825b03e425990c7013e430422584cf000e415c068849b00063e8c01a90cb025a06942e081db0a0a05bc405903f254e05649e7414f81f212cc863809f2182112c267800720ae034424d80031f4600d4275848b219604b40d285c103b614140b6816f100e40fc80394951ff503e607c800700063744a1f8b630aea57ca07cc00720ae03e486380d100063e8c01a90cb034a17049f2812d800a04b43c2814f006a027c8608789254e432c0039057000a000c9e78159200e00ce0198ffa829f027c8608449089622bc86140f985ba0012003c007000a000c7d180f9207e05d4081cdb3036903e6033800500063e8c01a80f91ff603ac12190cb035e040c94d82af06c2430c9a185332372032c85e8145a7de4332081c00501f23fec12190cb00063e8c075809f218200d48638103025b295486141038896133c051d3d50a661dc43fc8c3e813f00140018fa3013e3c7c05181b502f6200c82b40f981f24c3a051c2f30009027e00280811ce900160028f1f007a04b404f90c1096e1164739409f820605b4096840109d2028c81f809f219606ac0018fa301da001478f90c9006a473c3af81450296159424884b3218e1ce40a74103825a001478f803d013e432c051903f2192000c7d180350002025425984b7218e430422885bd035215542ab852d0dc6040c7fd819d23b605bc82b41a980063e8c076803510320edc8e7816f029d04b60028f1f007a027c86590c900063e8c00090c30a5604b404a849b096612dc86390c1279e5a04a9a412d813e432c86490c30a56000c7d180a3207e03b401a816d03ce430415d90c706560cea04fc12d000a3c7c25b90c10966431c24d90c900063e8c04f90c32a6a1fa44058c41029f293c82b409f825a001478f809f011e12cc20090c7219a119461c89d3071a42f204fc0051e3e04b425b90c1000200f4049816d013e415c25c8e1b1c3a06442e9804a825b04b400f8e3a825b57a4860857309d6000c7d180a3207e03b40028f1f006a000470d8e1d012a05b48e7875f028a027c82b84950c6a56b42b2814b034e06a47fd90bf067e04b204fc0031f464324051903f01da00d48e78763033e1ce4863809f03860a0a051c0a32196053c0b693cb005247b20a7c14f218e43240028f1f0146432c275857526a643040018fa3006a0b5c7fd80eb239e1d7c3f7956523a6430a16bc0a3219606fc2ba84eb00ea000407c92611ae235f49f041118fd2202c62040a3829e431c0028f1f219211ec0018fa3006a16f416b8349030e415c0d280a301a2076c3c4929310364fcc7fd81bb0222430425b832b06c6124a088c0d10b7a00d40d281db0f12206c3b1878500ea11ec0018fa300021144764800900160d8c088853486930b5c0028f1f029e431c01e90c90b7a163c0018fa31ba212dc8608a2d0bba394c1b28a0d1ff6)))) (q (q (ReplayFast.packedGroup 6 0x812041c241000102061c4809106ce45c2028c6c92a221882027c67713ed012633493c12c4a496c027933480730e3c33986d12b0d00d633882eb194d00ce1ca9586802f047c3d7401188ae4932004c2f70462005c00882e50011004600b8033002208c417b955514ba0bac0044017a1520bac00b8033044e00d200bc03300220bdc01c801705ee0d6c23b9106802f0bdc32d801680730d6c4aa8549220900d61128a6480670bdc11e80330ca6196c30d823106b6112423782a708ca00d201bc961044625ca01ad08b21fe440c880803b0c7607441f98f370fe22ae4a1f4033847a0bdc00bc35b220d004e23b865a80235c9c1188a6f05ee00261ad908a800f01bc039927b0b5e22e2002d74b1799000e05a82cb2d35000600081dd00020c4c8608005218a03ec863849d0006432422891d51935000e11b8001800e415c6c390c3000e415c0008ffb000614cc29790cb21921d540b693db02063c7a001c00900063e8c7fd80eb000a431486183f709aa0154003905700da004caac80110ed24ebc3a49395090a159400b90cb0ade40fc019816d030e3c7c018807d0196020c39790bd04fe07ec1319593217500ce0039057036611240b2801b23f5005e8618005218a0fdc26a8ffb0012004c21c80170c361a0a00bd0c3000a43141fb84d51ff60024009843900221da49d78485272a1dbc1f695590892000486792ed0cfa19ec134907f002e15ac81f401780aa0014862806d00063e8c07583f7006e1cbc0fd800720ae06e49d793950aca11240008015217e06b400b803303ea325c2e690c7089e4322019c0031f4600dc1db8749000e415c01a816d030e042478f82210105005e1df83a306ba29249f3401586e2489a008c005218a430c7fd80090026556422483f709aa000c7d180eb00aa01b401a80012d324f549a6967d063a432c81f90bf04d241fc01b8011090a1ffc39981ff1c0642ea008c00100e2312c00280108027000c7d180eb000a43141fb84d5006a00043f887f5275e47d4242969927aa4d34b3e831d219640fc85f80711896004670192ec80133fec00290c52186126c00490c7002243042528f1f00063e8c0758005218a13540039057006a00f46e8936523d205b481f90c9034e113429791cf00261d7a008cffb0252002624d80031f4603ac00290c521860fdc02a800720ae01b401a80010942127478f90c100924dec938936502da40fc0d3800901a642f440182930542432485d907f0a5e47e40ff8acc8013069c0018fa301d6430c0039057000a4314004876925264a44078814b055e15bc86581b91bf613cc86782b7057a42f414990ba8013069c0018fa32186001c82b8035246a14bc40190c8800f0024003812c8013002400390c70b82034400290c509ae000c7d184490022430401c83f5093a38c2008c01101de430a008c449000e027c78f8009218e170406881a5000a431401a800107ee00448608081219214ac79687f5254e1e2c40580d915b1004600290c507ee002400390c70b82034426b849d0a0a202c01992a71e59001e0088473006a000c7d18005218a00240d2924b2182001c2da80151e3e4fec0084015894a30d2003c011002a001486280031f46002426b81a500da000428a851d0936138c8618055000e4b843a4937127f63c7a008d0c92496430400290c500063e8c0048051207e025400880170aca525493090cd07060724924819a812b0014862924b218200241fa80350892117c71f90c2802f002486485bf006a025440b80a10892005c2aa40a1a192025440b80031f460014862800924964304028903f09ae16fc1fa8035000200440508de50aaa20a422693af2186120c27193c2814306ec2c780051c3638742958eb52186138c58b84450806469c2bc8822812b0014862924b2182002426b83f500021fbc3f1882727e2120c6f290c30936005c91d405181da05bc2b78ec92792318a00ac0090002005400b80331f1a430a019c009000614ac0ac85330066432200bc45f08e6430c29590c8802b0014862924b21820fd40048035002a112422f8473218638fc864401580a23fec0018fa3002a03a4076935f207d00560288ffb012a42f4453907f0156028492590c10012069400290c500063e8c01a8001002a42ec15f82bd03fe42fc86780170ffa50bc3c5807100de16d482181da802b01447fd8095217a0abc92590c10012000c7d1803500e6005486782c3217e070461890c30146079c0a290c88147000c7d1816d02f65a7478f4015800a431400484d700063e8c00a942f037616d481f816f18b1025600082b505620adc85f90bb219e01cc3fe4051800a431492590c100120b8478f935900063e8c0758005218a135c01a844908be028c8614009800a431400484d52186133486384d9219e117c117401180063e8c00290c5006a3fec075935902ea3c7a004c0f921960024008814f218d00460a48011219e03e486480090892113411790c2801300448678111217e432c0008e1b1c3a03cc0048095056a0afc85e8a1b00a258ec866405180063e8c8658011219e000408890bf01e6002404a82bf143606fc81f816f01da070c7fd81a301f2432401a90c70b921ce40b890c102c6430a004d0cb000a4314028800900aa3fec86180cf218e058c860849d0215033e02a819d218502568658011219e13cc08890bf0346) (q (ReplayFast.packedGroup 6 0x4afca868d30839f073cb18431383d631e20b5c30302d5050e1138142861b0be43498bd31a1a2f6a170d3db05c207ac02542f994ee482c56842f592f61a4c4af42e1870e3fca161cfdf1efa04ec7c7420d855a227c15141f1a7b6285c15640ab85861c9c8e8923305c202ac58386510e4e012ca3091d081570b0c170804b0f4a48cc585820d0cee1c9c0f886fd0d8a1abc70286c11a1a4774a448a590b1e02ac38f83852e7a53ac1c581131f86217a170c20d1c0a48cc04182dd84a2094c00e9616859b3e6c7d084511f3d0b0e39382c32a364742161d233059a2f34166820d03e21c9c37e86ad1c0a474491982e10ca22ec417a82c308620b7438b83870c2e35ec92784431f790bd61669233177d0bce32395f085c30b34919820d05e619dc0f882f506361ee43a095f105c229f217ad233059a0bd2179c2cd041a07c4393923305e64bbc17ac2e12c990bce1c2964d1e390b8639386fd0d5648cc8b9804b0f4a5baa16ec7270dfa1aac919804b0f4a402cb7542c3a4661c9c37e82cd05862f1416bc6ab25890b0e22482c2859b08340f8872723a2381491982d70ca20c0c120869300020b341c287d727062ba216bc7270dfa1ab48e892331c0a0834120865500024b2ca04941110be185a106c04b041a07c439386fd0d56381491982d7178e4ac43dc87412d8a2b1461995f085af3814688820d1c0a48cc5e383030f4a1c9c37e8c4d0eb63464aff8ac484cb0b947e9420d9c0a2d420f8c20d1c0a07c44d0420d841a1c9c37e86b11c0a48cc16b824100020954965940904a250441669197003a0f941c28c2f13962b2c79382651a410b5e16b87270dfa1ac4106923323a238140b680831d8a0954965940904a250441669197003a0f941c289cb05ba19ec8938bcf07322a2216ec779158e0e6494a42d78e4e38148e8923305ae07c416e8ec504aa4b2c1289411059a00741f2838513962734519867b1ac50b76041820c85af07c451b42cda59650441f342c39c0a1c9c17a91d0841b07c4106923313e2041c4bc420da4662bfa0f8c7a50095050e1118ad08077012c0f8853d00761b8c40a95090d8e099c43391950ce63a2c0a1838b05d2148c10286032aa107c61e3881503e2083436586e710ce4654772953e83e307c402586e329a22b9c11cc6670207107408141f1902a07c4b349376841b119c67641f18bd200ec0f8820d0d961b9c90891a310d2102c10e88470b2108360688cf883e307c455e8b7519f107c636586e710ce46540f8966d16963b945ab41f195963b9455f403b80765bf401d8549280500ee52182c30d96012c01d96ef1a421b9c4348239108e4d2ca4b847b262e347201dc2c300961c0c01d82cd05ae3e0c339820d04ce07c49cd886f189a14ac41c85eb2775083617496eb2d8a08320f8c5ef0d861b7c9cd858f25a207c4013801b061a0cf216bc2cd08920b5c16e8925145e248c0b942dd8892525c4938a31125205ca16bc67b0bd61b2c133939b10de14aca8742cd8892344c838892b125a28cc24d94970346346201dc2c327ae099c437874110d2211c41a86cb0892159490892a3007619cc31942c3889233e467a8a29123624640b9420d841a5c420f8c1f12dde41c416185ef2e710b0e8bc96b72e210afe1ab8e711f890af6175898a85770b941758aa2856f0b94afb42b184ea16ba157cee320ca403409b8fb48543415482c825720cd0a4e9518b52828b05140c381ee8507156439286510df204748e84279870e565a135c95d04c719ac0b7424bacd232a2121d21b10d64cac18a41e78092079a0b9c2670ce657ac437858923324e6c15a858b0e8205cc347423785d657aa117c3992b7904b6328812d18f108863568da6828b06cc0a240e9a1d203a2106c6cd23ad07fe38183ae83f725a4ab541f9a812517a0d7c729035d07d62fb94a883cf17bca3541e58d864f620efc71716e5077639491e2807f00fcb9741d98d865ae20e8d2d103c907066628ccc836b0ca4ad241af8166268a0d6c3b50e062e9424b40498c961d442f88049249d06ae07b80568347099c43787410cee4664a4d814b2afa16240d1417381a613440b941a9a95e012a0b2d40b02c9069e7498ca2834b07ac050403985d600e20d1c1b109a20ad4687419f88324b5a028c25700a105fe0cf822905ce0a3c0bf8181063505fe91b87db02fe37aa0cfc2290f5a1e4490d87df129e0c6a0ced5c9043105d69be898701ce360c9d6954482e34df46a3416fa6b20184a3e841e82d70b941118ba92b05058e11382eb04be3b4c3cc4161844e0b8c0afced51d2d05662078227276a0e4a0a7c7512739052e33b957e819b5834348407f819a01fa0a4cc9f181a2aa42148b2c828b061c6444143a28a4ff427b851e825b071c76141298c960ec2088c5590095042e6aa804a82131ca40f58614820714349ed84c881f71dac4d983ea81f30c2489e40f58bd6462430f40f38d9e561a078d26d214503be6be953081db5874576822316f903ae5378e00806f255401b40e98752465a06cc26f0a0d0346339866b0285033eb1496d88197041c57f40ab96022c2c2cb8b02814750fc7f940a1a6b23fca04fc37f04de0e9c1bc408f8d86199c73b94f50cfe0e940b0815f04de023c522841b0c71023e333801f0846023ca2c91752e6217bc32c40958cce1c0c36180f7010e46a417483091a7e) (ReplayFast.packedGroup 6 0x22340e7889b0226041c95e800c838338bc49681c11249073e00b8559034b0e1c0d241c180ce01ac7068e4b284905667249430826301b40338f66821f17ec371800881ff366c6c8868d1b4903a61d59472819f4c4415640ab805a5664b354027819e0b7401380e9252e02ac00b93db01fe525c08788db2a3603740cd82be821f4a5c055802727b6005c08780dd00b200748e383e70e5229441539482821f4f6c94b83e51fde471c264801d16c103fe9ed947d165250ac52883ee819f4a5c090962327b60a8c00b80ab064e0b7401380e901fe0074011824700b2017c05980b701ba3fbc05181dd2ad6033a07fc01702424a5c055962327b60a8c19380ff004e09348e380b507ce236c3948ac9021e07045aa851b10c612d2067ce71019e3ec47e08f97050e56a208bcd931b2a1c6207fcea71591009e16e838506fe23441c392bd0e2e03a494b80ab02420efc07f801d004e016402f80b301ba55ac3d1813518021a14850908b1f2e3c547f890531d8204e401881a1183903fe1c28387257a1c5c07492970156048400b824d238e02d405f83e500c2236c8a8956b10b639c41938a6f1f2d03a694b80ab14960f940a18387022e471a055c01706ad02661049032802f005c025407988ca4fb200bc0170e4e4f8a01fc3a906ed005e05580990e4e005c2ef85e30a26158c91980790262355407f93db007e285c02c82a7282e006400d86f90d62056411080e9039e3e0c11389de81d3144cb1b81bf25ce03a20e7c6831e023c342978c332061056611082cd2d1902ae39380170bc6144cb178a171a6d0266393801708be178a00bc727002e58bc0e38d36802f48cc03c8d550e4e04c4055809902b2005c4b681ed03d6071c0e789310ba2088411393371fc5073e393962f27b625b491980790262355407f82a71ca608841138349266e38ec70340ab8132355439380aa82b31c9c01f40178e4e355400b809901570564223850b1ca5026600f91d8802f4f6c6aa80ab2466005c0fc872703d60f7403c8131038e073c110868315fe047c04c89a125aa09047ff41cfa46603fc03c8221044e3e0a04ccf7704ae3dd200bc1eb01560f74919872700f204c46aa80ff013208c40e782cd1f3a3f6c06589a10db2005a0e7c231039e08867ce80cb13424cdc120825a839f593408f82c3001a3ddc1438a6281ff01e405587272466073c4b682af00960a8409882d701f658bc09693e31aaa31e428683dd01fe1a0c4dd968d04423e7409c92d51ff10b5e393803f00950b0e7ed8225266d0abe02591c50cd60e14393875b055e52ba0e7c7270096073c8e2875b22e60abe37c82a701561c9c72985e32d8216cc1e784eb00b5073e919872700f2012c09882a1055e0b0c16b8d5527d231e428681ed059a073c4dd8c0b003e105c8f541cf8226073c7ce42d79652012c393942b0bc50b3611394628587012c1898278855f012c096c12d0cce05ba098c76b02610a86118812d1ac908867d08e372125073e99b80cb2c1e2fa20acc4ef1816193c428414382264f6c5258ff2826358d42ef40fba7b6505a03ccb4901f6089c19580790e4e1b6c37c864f1946192c1709233026208c4a3e8b29059a050c0b58fda826301e439386db0df2193c131923305c201e439386db0df22d2407d864f194604c42f4960f1dba050e194897a82632f5c0ac8cd481f72d2403c87270db61be43278ca30c960b8491989a914722f4c08392b50f761d0c0e78d2b0e4e1b6c37c864f28c101e6679923305c203ec03c821d06c204c458083291e3a2f4a098c24104b62d7451c8d31020e1f5a03cc2e102262d2491980ab05c24f6c11080fb09020d8409883cf02860f641508a3917a633440838241256a00343dc807910722b440fc8d8d06310a86150920b13e50a862f381071db9050e51d8b5f17aa334c6978107044e00347b98f9900f20c7c56981f91f2104c691982e101f60d84240813114762d7c6978107044e0cea098cb4924660b849ed80fb06c212040988329020e482c51c41318676050c11381f917a609047c38fab02763dd207dc2af0e4e48cc32886f90d5a04c4b3386130e2e0a84099935b01f50a8615781311a6e10848ec82af0e4e194437c86ad02621a0c919966705ea0b8469b84210226016492580b501be094c1509183027a0b0a098c2e1055e044c328822124660b5c6fa813105ea071c17c89e10b162cfa17cc2f91476162c66942f985f227cc34989ce85f3041c16142f592da0bd44d542d78e4e0abc32882d70df10886157872705f2194411086f885f30be411883850cd60104a21934485f34f6c17080ab24660d8c1b2811306ce0f7417c830d1a5e2684b20833686cf0b84089836324660d940a1848105c20c344d589a106750d965808b5f14ca503c5ae436381560abc9ed83850cd60ab41ee8c7900950be656982f914c90d864b6897b1356482c4d4434b844a2d0a1a4c96d044e265a029c0532c790cfe1cc9002819725e406589f086773e147d0813b1ee50abe4cc8ca319e60b8491982af06520904a3e80611f16120459480b501ba094c86d813d02723faa194cb01020e27ca157ccf324660ca465196cd28fa4d6403093311aca3e2c2408b29016a037412982af0676090412b8bd10a9a3e8219dcfa91f5611447d343298652328a195c2e102250ca6a3e8f8b1652518431f43198e4e))) (q (ReplayFast.packedGroup 6 0x1b667e830300d7089c9bf8d0080d3294c3398a5680cf041404040659d1607dc2cd405b8a66328a005c069125a002c02d884910d6003a02dc00b00b601b4033806b013a251c33286970d361b9c43488730f5648dc3f08e191176233418b9387062a05f410e81ab1145016e005805b0dce002c36386cb1279016e04b806510d2023c052800b029a2514047805b2d8a012a052c38500160534423806d00d6390c4a380a50e52250c2c3891701ee162445140a580b64afa047c0db1159019604b806500d32324b34800a80b7016c0e74065814e01940538b5280cb21a405286c310422524054837f01b6508c45a806512825cf4034406580161b8c03285870b02244c047893e81b721a43d5806700d638a2054c7c5286223a2053c09d126502964a28947013b002c036806b1c16099a04bc06d00d6025c43488471206390c47f409780161b9c36588f6801f00ec375400b812e002c00788ac8017002c033806b05ce38643c887df07920734052809d12d90296111896c813b0b9c033806b1c321e443ef83c90f5a486c0be831a8017002c44d406980d201b449f8e691275003e0078932812f0564479400f812e24b4036806b1c8621343e5800b00d2003c730809d1129003e0ac800e813b01b40358e43109a1f2c3c1806900ce398445f8983039a029204bc00b012e027405388a10b16244a053c06d00d6390c3398604814b041c0c1409d812e056447781590016162c44b4097925e002c0e783810cd606a2005c92f0016012a01ec2e7012d005638286bf06ee4d1c0808528801f2364a1888c280171b040b68159013a002c052806900da01ac2da8725007a0e2402d91ad295e003c14f80152082062c0c38faf20b6062406d90f90bc604f40ed878908d21d8c76490f4802b016c3608725235a0054af995ef0bb615649ac401580b60e24a57829f002a15d4035806926b235543418c3320890056392805b0d8246b400a8187031a04a200ac7250bbe17842ac963e801f1b04392805b235a3a24033806b001e4f4427694dd1e5600540ad85751e663784770853311ee24e4470893d12760e3c3398566802b13b4a6e8f2b0e4a019c03595f32ab657bc7948f2f0bb6112ca0e400f80b61c9409880f5067201b4033838900b652bc14d8f19052a3cec3608725235a3d8c0078f650bbe176cb2781e329563da40538f570a56095c7918211002a08cc7a740a780da019c0918f66801f019c03680f50712016ca57829b1e320a5479d8725001e3d5c036806704ae3c8c1608f66801f0ce40df806700da3d8c12b8f232896055c00785630bc60384aaf400f8672027405480a5014e01b403381850ba24e8c0068f611dd2113c09c800e81eb0e2402d94af05360a54034806701ea3bd40cb8eef028a512c12b8ef0831b57bca7085250af50626392805b026105160f481e300b61c94137886d253a04a207ac05b0d821c948d680f502b657ccaf781298262176a07ac0f50aee15d46f086c10e4a016c8d6936d289604a4a7581318ab20772094d4dd00ce124c20494cd125204a448d81311dbe3bb2098c0670a6630cc7af41299e4a3dc430e8f5a81eb5274a5d924480b701b4033806b0e0a1c0c6e4805b1ae607b46bf405b9b92137c381870501224b9407a801504fa016c061849481eb37246bc806d00d636c471c88652a32390201ec72500da019c035803d1b924ba46b98e3925ca49cca8c85e0807b056401e40db8e4a061cb13856301b500f639280f50ab204a409881892c4e176c0f4803d2076063c19c94b71c7500f62ac962703d21c94b6085db0e2e06340a295c7007a06620a2c1450322547c645419180da019c7b08f55095224320c6c7170ab201b40338e4d24e259140068f63111a04e49048ee8831304c407a8129031223240e485d10e2e01a411088f312665a7c46e41898a264c9450f85590e2e066c4d6965f1a6e19b2098c12901ea35542ac8725295e070428581890bbe06440c681bf08ea16cc2ba813083230e0c6aa943f125201a4033806b1de60ce446882d91de23c1c30e8efd08ba3c120c4c50b00ca52bc39286c100d2019c03585d10322062470f8f031de60ce416782c526da3be477a8f070e3622ec1738902838352bc1c189290e4a1b04034806700d6589c2ed96c103d206440c48ef30672286c4688f071de218744dd8efc8253232439281290e2e070445641298e4a03d42ac92cf03d21434b6093e91aaa24a4360806900ce01aca57819103123bcc50d8f070cee24ca07ac8c903fe093439286c100da019c035824701ea04a44869187128a22cc47e8e190f5220bca10412980d2019c24d8583084a22b44928909123e08a4207815b207a48b477d40f58e4a01a471781291252096c07a891b121224b40ad918f086219c4341904e84b7019c03588a911de244c70c8e4b12dd03d60358583121624d449f84310daa19c407a424d8706091a0ffc1ff0706091c46441ff919207fc123c06900d622b446e822328dd07fe39281ff0b9a0886a5788c90e4a22b40e0890d0b06247c0ad9435286619b4a6e936d287a4cea0ffc8c9115a0704486858310f6247a0acc04b125e005c2ac81a502b107b6a5d81fe83bb1b0474491ad121224b4492890d1c1a103ca6041cf82d237220acc04b125e073c464888d115a226c083815911ba1c142c591731219073e033827f1192) (q (ReplayFast.packedGroup 6 0x1b7c184833d0e0a1afc1b88199296e4782051c6df0bde023c18486c30e0a063c02b822b000e1afc1bd8101080a028c05b826881470e04aa286df0d0e0484324408f807606440078869246e02c49798223001e21a40c8808f014602c433385ef246e4bcc10e8617009606fc07b88730fc23c2454b8de3159506fe91b91cb020a1f141c3900b282e07ac25b92191a9102c6051808f01ee2a240588223032102c604780a301ee003c27a8a888147028c0c8800f10d248dc02b821d25e6305a051c191001e21a491b8057043a4bcc00385ef0d861b7c2c18315181e237c612830109fa1c0c35f85250a4e075caf68a88811f06440078869246e023c02b821d25e65cec60b408f8322023c00386670bde087430b8423014602c20bbc0892d8902c633385ef043a185c8c084230d86003c43987e1009605dc0588223139a02248ff8a0d26060e3c51b41778096199c36196a904461c0c5448c2f23fe2fec11b8c2a8163161436f800f10d21f1491b91cb02ee041c70a826106160cf44cd40a381620172047c191001e21a491b92f30dbe17bc047818f062a0c0436180a30456237c19e96a88147023c2f7818f0322003c434923725e61b0cb54800f10d248dc97986df108e0c5418d869b0602237c19e830b0ef20984b088c2e811f06440078869246e4bcc18a8301011e5aa446f86670bde185c21180070d861b7c3818216811f06440078869246e4bcc003831b062a1a6c209866710de1d04423860d0ef230bcae2867309ee578432f4007838206fc2f7808f000e525c0c886df01461c1418491a5033a493c6fa85290396213c0ad94ec839706440e085ef011e001c36f9497037e028c0ce838329d9067618483a506fe0672051c00f10d248dc10e80a325e62fea051c00f10d248dc10e92f3063622c402589ff070e07ac05141c18dbe19a40fd41bf800e0efc76541a394e24ffc58d419f9aca4d520c8c04b03220e2c0cf864d2326068a0cfc191033e464c1c581a396a616b45ab419f83220e2c2f786df000e0cb4320866f23322d5a0c8cb57001e0644437874116a619ccaf88a628323067c0c89376833f17bc0c781910d861b7c00788730fc21c0c0d596c5033e23144608675119d067e38196c500ae08ac2f7818f0cd21b0c36f833d1cf6067c8c98b1116a62d5cb7c8b1e832306440d180f70bde063c36186df119659bc19e87032d8a1b7c371824906b60d120d5c3091f022914015833c8347298c007886f0e8257c45a9867316ad066e11b8b528323003c43391952e1603dc5ab8b532bd6563416d9385014a165c54c418f845a516402b418d83d60e1c8d4819509be2baa0c5c729043a090c13f818d260a062c0f5838725662bac105867f185506363d68d0505ca54dc2c1826119d219fc1448c2083175adc51240538852281a005c00b00a5062600581a282e7002c0b94185801618c20bcc00b1771026e0059300800f1934a4b85ef0d861b7c0bc818903ea50540c281592e8e55ac6439667083223ac00393071cf6077c04d90f1159106162f7864d030a062623184590c9a23940bc8189292e537489f845f228e18f421d8e6d0bde1b0c36f95cb2262127402089151cf63fd20c4c1790c9a525c2f786df0c825004a6e818908b6114c47295cb148e36a4b2f88eb25b23c3c57941898c9a451c2f78641292e537422c864d227e525c2f78a470c2244c4475870f093a3c3c3f68ce682f305e42f7808f0c9a0616090941482f3193401d8463229901c636f85ef00e101f617282eb154d01c618487050d863fd2031c1210cb6018c02b951b12ed01a65d195952db5018e32d81890dbe5404b9382f700c61b7ca80823b00d20e2c03e8b2b07861f743cd825c80d3196c7238309234a18b436f8e450bde470488482490612196c4758781153a01c48ce8717070604844e18069211640dc0ec858b08462d12031c2f72e4e05e455283090dbe5c9c1a2838b07861f743cd8063043a097a031d727154a1b7c184834507160f0c3ef874105ee391c00486c3234a018c4bb96651575018e36f845500c505e657b91070c5a44243398af280fb5c9c17b807d04460484845407dae4e0bdc0bc807d0c361964883407d80020c2468d86df00fa0d120bcc0012e4e0bdc184831d06ba3264111908b220e196430d86df068a05e415c903904021e3c961826d0ce606148844179a116438c97d92f7052e0dc479b8dd3208e05e450c407d8716088c1e187db246e1f7c3a087ab063a4634147831b20720604018878f0e92599434a850300f9062659c8ab30dbe540417b82b70446422c0c4864b18ba062c65d8cbe83172a44884838b1b76506a0c4c2f7056e441a0c3c30305ce2d6a0c2cdc704d1060e597840f16790596111826482b31fb43879624828b1bdca3041318dce21a491b92f3184904a63738869246e4bcc500858b1831048e3348636822359a46a140f582ca53d206dc081245e4902063c2612a6d02a66a08d551a75029e0888016814b0b941758a9a813b0e0ca5740979e4e3b04142908a80ff1004204864880ab4fb403080dd20e6037c88380e1228e031c9ac8f4b22720154267805f1aca4cc4a3e802f214a3f1489890dd2e120a1c3c9899100fe0b7c0e5408fa0c2015a036cc6d18ea4774637406b99fa01b4612830500d501b667e806d2cd2340a036ccfd00da2f043cb816318d1) (ReplayFast.packedGroup 6 0x19a465480d30cd64b6c3cb834f002e513c0ca93ef20310656a1b8c112a8e2cd2078c19501a61e5c96d834f0e1e03c43f686670c1232dc3418149226612bc25184a91e9a45042d0914881e30654069834f002e1c5c3878ca9046245fc65181dd07ce0fa49c980e30d4635a407890a683bb0e2c38786d12c3e2d4c5588ed505ca215443f908b0d2a1c8497a8d8509ee163c2f08cb4832b034c3cb8185997a2cec60a84291569034e5978caf049632c40698caf009607741338869246e061402b821d25564c1418d83151762041434d81df0e520e1c0f592b3032a304c0ad85b683bf099c43987e110de1d04434884703be19ccae282370cbe127c62a41df98b6304c70b85b6830b034c657804b03ba03dc0c28729070e07ac9598cac830b099c15b95eb15620d6462d40d3995e012c6588cad04ce21bc3a085b52bd619cc8cc939b056a571426880d303be22640c288072d0a14120efc90702e507764638b5303ba27740b98b3a83bb2d4c0ee8729070e07ac9598b3a83bb077452f8b5305d22c741738ea9000e2cda0eec6c30cd20e2407b8b532dce2cecb9e82371639076e33981d083b30e6c0e4838f1a910746424888129fa02b20e7c3052a1632a20e5c6d307323b3c98541c189d616a20d4c389043d06766c08cb883230bdc845418f8ac20cc204bcf27012e1d4c79b415fa8160c9a07ec0070cb103be38280fc818f1944abb409b908e550cac5953e811348442f4860080db02240498c73011e01b4637809b002a31b204dcb1f012659a4639409380da31bc085804b01361b04047872501264224a764093812631b4392809b18ea315c360808f255231c47108c5e81372c7c5fd83050096024c636822726fe31c2049c08f00da31bc32580ee811f023c6368a9705ca08940af8b1e811f01b46378089011e001c639408f952e0b9458f808f17f60a24638408f811201b4637864b11ea0bdc54b82e5220e018e2f783090e0a192c36186df011e505432084f124d6018cb3d408f8bde54f418487050d861b7c19687812b92040438b81fd278101b6036867718e901b60368c6d011e31cc049809b018e012c077c0890cd21b74abb933c818f19440a2804a8137186c341806d18da023c6398093163e39bc0258e8902263b1c7e34093952e026c5fd95f10126215204dc09b152e0b9404d8a97018e0e0c58f82231d8e0bca063c0c718e1026e044830918ea0e0404d925710fe211c63895d505b601b4636866912de098415286692689026e1c08c71018e0ad404d40c781120c24aea8c748137022418e835d18ea0c241c58c710bd6183c1308661107a220c9bc81b107420fb4423885511e21a3c04ac0d309a2026a047cc7506be31c2036cc750bf6186c04a808f00d9025636786772912495a047c677011e0254347408f8cee023c3488095818e2152047c4d1036202243678677063a23c415a80d301360fb41d080950f72023ca36883f018f20d4a718b1e811f095c04740958d9e19dc2f388311072521c7474089812a315c0638c6f00a231cc360808918da179c025872501de31d433b950518be42246868a968113031c6378b9d0482022462f80c718de025462b8c7507c6215c4208b9d0dae19dc3fb8c668113031c6378089152e2e743498b1e8113199c0288c73011203bc07ec381035103be0638c6f18ea2e7419f8bfa80a32e7458f8303012a031c63786e300a1031e06382e918e5031e0258c750e4a031c63686c118e22e74369809518ae17a4339950518be03bc35a8a9681df19ac8448c5115b5039635e8e84818f012c058c64b0db62d62051c725009502561748c73012a194463a8b9d18ce1b64051804b1aaa55dc63786b10d5a400c6d3838b18a202c4441871d0b2e31a4a9094ec816320e4a868c70814731d43398c70812b31b404a8ead18e5025604a810b18dd02566368b9d24162c7a049d23720a22c7a047d2f3163d01c600382e880a34e0c636861b18e61964a7d8869246e0c5410e82b30bca31c433880511d5101a691b96a917464144b8540638c824cbc77340478d9614ea003c6df001e21a491b86c30bde0644047870506121afc038827f000e015c10e831b020a0394023838302b6374c7ac4047a0e25adcb7740078dbe023c038827f0146001c17b866700761c1436185ef06121afc0238617153e108c031830b00d2149c19e928125d6074403785cb1e3501a613f8309001e21cc3f092b90a52040490080fd07060e2c0344063832201c400788690f56031a023c007011e01c413f841300c6199c38286c30bde1b7c18486bf249e37d4945860d0a520254049833d008e2244263848b0aee02c447582d10c9102c638286df01de54c4196845480e30054058807081271c1436f801d0492082c22a80930992131c270857701dd02c600384130dbe023c05186e306b6018a038c01503221b7c04780a3001e21cc3f08869246e015c10e8a9706360414b888e170779018e371806300e1028e0ce9500802b1b7c2f7818f011e3e04361830901620cf4334803b014603dc0e59713002a0e2c0e096fc802b3e041c0870506121afc00a93610c1e03e408092fb086a131a0e5c0f706121c1436186bf03ca04049b1838b2dfa5c4c0e0c7cf2332165c3398d00816308ac91240a38146015c090805725f61b7c2f7818f011e3e04361830904560cf41c0902b0432))))) (q (q (q (ReplayFast.packedGroup 6 0x1b04735846508ee11bc72e8e670bb6396c2c780e3134a1f9c9ed8d7681c7399c9cd9508818302bc23a8e6a815f1b0c36085d680c7114402d40238d82134a00cd7231a3d000e00c80030d822b9c2b08eaa80335a4c001c003003201cc011806f251249ea001c00300c6030407183dd015d038e0718d988183018c00187150d821c4c0a38dc327de119423a8a4b27b606642648de11b5a030408b83dd24d2399a08bc6c106b65a5cb6e968b1ccd030636187150d821c4c4d28037064e3dbc15540638e2a018c05fd3db1fe5018e00181130d8202fcb14871300c502fe38686c101be1db415396fb1b3902be08987150e1a1b0438981172c52018e06f814727b6236c15384c90721000e735806300061b041ad83cd001e21bc3ce80bf025e006c903406380060b6c38a870d0e26261c0318e6b079a003c73e886f0f3a1d04057811302aa4c5405f81c31d661c6c34840bf8d820d5c16d86a10d5202fa057c6c106ae003c437879d130e0f3416d86a10d521c5405786e1037602fe879834c815f1b041ab8df7130e1b0c0af940b02a204ac9d48e131b7e05f401b4063818202fc35086a900c5000e35086a9000602fc06089870292018e1ee83d1015e07841a380628293000c36089a50e2a1c343898df71cd605f41ab8dbf037604ac37081132c520552001c6c101be1b0c0c38a6f0006031417e816b0292037c38686c1087a54742738bfd2e5905ae1ee8e6a80071a9435086c101860b1c178800306b605aa0c3c0df142e384a0c2cc530ce6313a0bec7150e1a1c4c09b897f02a903ae36186c1046203aa031c6c30e2a1c3436087130226018a0b5c6a10d521c5436082c9058a0b2c1a28375172a357c74041618d861b045bd41498d821a0c6af8eb8823719c46ae40d39e163562049ca6f1b11018e738811680b7012c04981a500b632ac04980d313222cbc03182a9239632c465183050f661efc09f8bb1210a046c654413f8da20e64911411b965e018c15491cb0f7220c4a458cac80c7012c069809300c61b0473b8c0e8127046c049804b00c6034c50e809d181d046e08d8c5719622cbc09f8e9a8127052404980d282932cbc08d8991020e073409f938b063504fe03180d3043a089cb128ca88237016c65540ef85d63b4c3ed88552b3a1a5206dc10501b502e634190e080b7016c658409d8e0a027202dc05b165d028e1c083092baa2d4a02dc0a3067e028c181805b00c6034c05c8a850e0a3cfc54983952772243c43f81c9246e0c5c998817d13920e0ca57936b155d02e603180d301de303a051c05b1556028c05c80bd8712565a05cc04b00c6034c360827b0e0647fc08982a90cee186c069868301723f9437b8fc6817319dc30d86831fc234a41aa828d181d028e02d806301a61b0479f80b91526028c71140b98cee016c36780d30dc6263c175869107160e5c42a885710a6217491b8773108246543f09379270e2ec42dd86dd061202e418b869b2776188426d823b069a264408d81d5027e002c29588170aa502e6154835d20ee565a02dc677165e023403180d301723cfc597867700b609fc5cc8309056e57c4111885510a60bcc3d591952a6e0a3ca2a826103020e2c1ba8383141502e6597805b017219dc06995f105ca088c5d8885510ae214c91b879b232a414418a90ef28aa2fdc180823b0716544a05ccb2f0cee023202dc6cf048219dcaf8885710a61f0442091952962188c9bc869b00b60c92031cb2f02c232a405e80630e2e1c3c38492bf011d018e38b870902c232a438792bf15561c5c38481611952018c2c180b90cce1c3c95f82230329018e05c87170e1e1c240b08ca9257e034c3338c9f1552241433982e7159e2ec40a483092baa327403187ec81731c5c384816119521c3c95f8ab5044602e438b870902c232a438792bf156a0b9c3338ca1197a08fc2c58c151442061c2c1815b1a0902e638b870902c232a438792bf156a199c6508bb1044606142c58a210172160c6824161996205ac05e871702c22a4c1148c5b0ce657fc95183010d320c1441b81d117ed05860b58161156219cc8bf8a7a832b02f40698aab289e024c6528cad05c62c24a968c0f01722ec20b5ccb1195a05ac18e827f2a161a643398227225a29ecb10961f0362081a0b5ccad1946264465880bd01a62ec408f8093222a2f6419140f1872a21f205eccad02d60d7405e86731676061433481ce817b05ac07881a7017a551c59d8a5f15fa19ac1838194834f26440b5835d01e21c5c387870919522ec495f8185045e0e6444087c1034d05ae0ee81df0e2e1c3c38492bf01e22cec5d9816b1569077e0ee80f119522cecb078bb283bb03c40ee8bb10da632a433387170e1e1c2495f867303be297c58795f110a646548d9871f0b1e0e2ca2786670e2e1c3c38492bf2d7e021c2f08db707d5077e0ee8ca90cce1c5c3878709257e03c45d881df246e55a45428aa90b16272499896bf26d62ab20efc0f103ba2ec43698ca90cce1c5c3878709257e19cc42a887f2be21a4438f8a8505b60e2c1f596bf28a5077633980f103ba2bf4113948b2b364c7441a88552be229cc335849f175d07760ee86730cd645fc951883510aa57c4b078a5e83bb06541818b2e832b1b4cb078b2d03ba06542c7828b093a3ada0eec673030610b20cacb2d08f611f459985790a42060c4ce40f181e2) (q (ReplayFast.packedGroup 6 0x341400a80db01ea021c61d96b7151503d60288d05002a0e1c08440db80d60144682826710d248dc0718015070e012c39481eb01b64acc3338adf00ae55a40c58be281c70144682801501ee015c10e80eb260a038a075c0511a0a099c43391950d8e00545a995eb1d1650b402540e380a2341433480150096036e00183870e5207ac8d492b32d4501ae0288d05002a0e1c035872903d64acc6a1406b80d630dc00a80871a76014468286c70dce21bc4338741232a014436380151a86336caf58e8b2b8a563466b809385b60e2c27b858f2b1d01ae5b380511a0a01ac30c8adc80d73414028801504ce25d49828869020a08743e2808119b901465828003002a01446a280f71a0a199c0358705010e46a46428d4b0ce62b84af2870716d901ae5708d4b187a10a45b6405180d6341400a809300a230f45708b6d060a57fc6a5405190aa0054028809104e5014606d80510e1e341498f8d4a81b7341427b95c51a9502861c181e12945024e0688d4a80d702fc5b6406981b60da2028c003002a461caba8d44806713f402d4015a8060144515849b006600540498d0500b633f448e9497031233fa019d70b14560054682810728fd005605080690bf6024c01981cd00d6016c0258d031aaa00548ae80a507921f6c41a92370bfe5a54659406980d2024c6828033039a01ac681805b009616d406095770dba2f02034c033039a024c02d804b1a06355468287b7072a01a2060c6510152511456e403380d6340c4e880931a0a016c0258d55147e1b3c00a8a1113c619dc1738541006628f44fa80af8ca21b74abb406b9a0628ac00a804b0126016c6aa85591a0a01ac5908b69039a1b3c33b890f0b360e2c1ca8b1316060e0436e8f6d036a03e2035c0150096024c02d806b05065a9a050c0152db501ae2fd806a81275c2c5158015012615446828e3310e21d0c03681cd0281024e51a809300961c9422493e2812700540498a2b039a5b6a049c01502262d2c05780930dee1124a158f8e812711247c481ef0eae200c8fd93eb25e101a64878b68802b012c04980692e1600545d184292d51024e06080690e52005404980a1146a003c433919510d2211c682870506120dfc33f8a791c5e0984056958b1a810306b8580150126028451a800f10d248dc68286c70722087418a812906020dfc33f820b1bea06f2034c0692dea2902034c0030182199c73b8015014228d4007806910d10306b858015014228d4682802795be55746a1401580961ca4013809b002a038a04dc00321110056049802700961ca4a7a8309070a028451a800f10ce46544349237072208749cc831b036603d439680150135009e025802702ee0304071c9e30b162d02060c0a1146a012c0bb8391043a34143638130804f33f4001804b014228d4007886f0e8221a441a8d05004e19ac76891ff16a6290461d816926ae059a05fc2271da5028602580931fd2016c96d834f2806044c49b80a0815f041c51540a180f2546c15392f081275c2cb7e806b0006012c682970b14562f044cd8303256a1ecc3df858b027e330c61286671ced0146661858b1455009e1c8917d1449008e18e805107be0c741228d168027034413940038e264f6c05087150286009c264802300061c3400986c30d825bec26980dd01fe07c400488a503d658a2013c0270126004c23a845f1d225b7c6df40278d4a008c04980af08ca1a8436086c300061c4c23a86530c92048405080130a7a1c549ed84c9055a002401388a5066603aa057c01300061b0c38a870d0d821c4c0a180e301c2285c0f880091cd605547098d6f05864e14b4440a18126008c001846f08d202fa049c09324965a4c02d80130d861b043898e87089a04ac7488c7b26b22242049c05b0026024c06096931d0e1144751409380b6004cb498e91089e3a8a009c0131d565a4c01180131d5e000c72880a108ea024a050ceab0027004c05080af01c7008c00180bf9d7239543468ea2815f03842e58d8a814311dcb494013802636cc75582a70027004c75586c10abe004c001870d0e261b0c38a85e101ba39ac0e38a4b01c607c40aa82c31c25004e36186c10026008c0018eaf1ca2024e3468e9e80471b0c38a8713004601041188dd904164d12011c0a10046000c38a8713012611dc9ed82ad02c1024e04980bf020a008c05786c12c52134c071c6c127b6505c1ad40bf8046000c36187150d821c4c707945d14dd024e38a81430e26000c38a93db055a008c36186c101250286a15802300061b0c38a86c10e2635949ac80a1055a58a40898092804702fc06e8061015e02fc06e81c70046000c36187150d821c4c0f893db11b60d6c07688a517f2384a011c0af017e037400186c30e2a1b04389802301c607c49ed88db06b62294264847508e63aaa071d42b017d008e071866f04ce21bc3a080230a7a528441240e3817e071c06e81b9143613cc2c781170d46038a08bc66f2735038e00187150e260a940718e511c1e38f41408aca81c7540cb4840bf8cde038c2c78117273602fc98a412b8a8a5a4208bc1170e2a1c4c6b280a102de0e4208bc117017e044c6ce80e30b1e19bc38a870d0e2605549cd84750bc626e208bc477022e02fc08941178e1a1c4c38a8154817f1c5405f40e380961c342f08db30bbd02be057804a81831b0c4c240af815e0304731866f0e1a) (ReplayFast.packedGroup 6 0x24440b94067889219ac03380f9011308dc0568a1311f605ca033c0ad2d4d00261708008809b3d7400a40098dc600240568d17009a02b45a9823716490136087809305d2003c43487c5246e019c0868089009a502c0ab95d927510226087866b01260244b318db901125494a64404d8cd60e24082804d063608740948ea504e205d4a6b409385d2054c0078867232a21bc3a080ad0d8e05440498c9082a7003c43987e110d21f1491b80ad19262df4981806707160814624410f815a345c056810f02a2005411b858319c1054636382e9001e21cc3f082eb0e7e378c1c582050219043e0568c6c821b02b46238237180503fe0ad80d881273a2cae295eb0126563206cc3831ba62a0a056cead01b2043c0568c17199e59dc59e40ad999e1b1c007886b015a0e0418481db19950366b34800f10d221bc3a08b57021a2d4a067c6df01fd022638283892532024400788730fc219ac74c81990112054c0ab8091071219ac98480cf01b102260e482db01120f24036410facd2043a0a6d2830175043e007886916a602b443787410cd63b445ab40ad821e05340078867232a21a44238835063a0efc0a893d70bd24a8cb0e86c70ce6515c0568e8b05f6163c0d8820708f61a7c290856d0af200520a8c4ff001d053e18e8b852de105269ed8d972c16505a0a3c559002d04fe9b58014826319cc1e195870fb61f7c34b88470e820df2095c583002904a61c0954509f1045e382804b012b19ac04a40c191a23d240604111838e589a033d2f323960874033410d908e20d42f486012659042610280148007000c0c640ff800606aa07cc0032e7903d6001934681e3000c8d440ef8006461a075c003258d038e00192a881b7000c73b40c18006239a054c0031c45025600191fe8113000c1ed408780061762040c0030d7d01ee6b2805500ae0204174807b179a5adc025817714e901ee01d805500ae020436686e710d248dc174808716ae01ec83e40878006015c33396b71112012c0bb8e7715110206174805716a62fcc3738869246e2f24ab48ac700f705dc02540558dc6196c371835700a900f636e86fa804f01ec83440158096009c00a87250101005601380a7009600f401380150ca2156423c934e802b009c0258559002e00f45908d551902022400a8f6d24162e8200ac0270096156400b803d18ee02240138559002e00f45908d551902179c68286d1002a089c1a8867723ba3434a0c8c8f153620cc41b8531071254540434089807a009c0538c7e807b00f45a54051817e0bac993403d804e012c392816300a200f46aa805b012a02a43258088812b025468282e7159e340201ec16300a202546828cff007a2f02044c09501122f22054c05117bd025604a804a814b089c0774095812a02940b18adc814b0254052816300a1029601387251a0a266c052855901522f7c693830301e102a601383bf0ab235546828351108a11d401387250bb6589c2c781c91bae47745f040a5817a005204ac003077e009c00a85fb00a2012c3928abf2cf203dc33482831c4606b2044c449004e0054b6486672aea17c45c5814f251a2f82040cb2900c250acb71405180a22afc00a80270096020436e80c701790206025805115ba3414ae680150712009c392821f013630da028c04b004e16d4682827f0dba0efc02882f7018e016c040864b01120b9c00a816d0446097c3cc879f0f3a21743ef966505de0292044c2e7002a26c4111867724423a6c83c82f310aa260c0e481050f560e0c0864081804e1b7406382e70446359484a405185ce009c2da8d0504fe1b741df89af05ee014402d8559015255dc11886770182088c849806b827a0bca028c9af04fe009c69385470462088c93e4027804e014400a800f10de1e74035808101ee015c10e808919060bac12f40899a0a01ac0408051002a03dc02b821d004e0ba40078867232a21bc3a08869246e0c7436395eb2b1a3a2cae2808925e608dc15a81b111f20e841f6809481130144013819b1641020601380511a0a020463f82371a8502060288d050d8e0204007886f0e8221a442380db01c602245a040e381022d4a06dc0511a0a1b1c040806b001e21a44238835002a26dc5a9408180a20444013805105d2003c435801500d60e2468286c7010208dc043cc7f19062ffc339830903a102060288d050d8e009c00a806b0712003c437874110d2211c3e2923725e6472c0ec821d020a31fc641808101123182035c08700d63412052d2370f560a3c18d80310e6d01ae028800f10d248dc03592f301b60294af540db80a2009c174800f10e61f8443487ab002a320c56f8c3b2b2a46341c183091d41029601380a4810f01ac01380a500a23414af5822315bd01ae013805116422d4c53382e72bd63412013c05100d6053468286c7002a021c02d802701c62d4c06d8227247219fc909810504de102c2078bc319b1038e0078869106a4a8c06886f081b7036c5a94027804e3412043c05100d634140438027801e21a441a85fb22ba4a8c0138292810f021c075805100d6003c43488351a0a522c06dd6771875021e028806b029a003c43488471a0a00547c0867f074a53d4130827104de055c0a980ad0a0e0c9c66c8291270a161c69e406b80d6021c0288d0504ce21a491b80e3002a0e1c025872903d64acc56f905116a5021e03580e300a2))) (q (ReplayFast.packedGroup 6 0x606218805a82fb159429440158afa00520bcc57f002905de245801482eb123c00a4161891a00520adc5a50029055e2d380148257056c00a410f8a4a0052081c527002900fe1bf803e81b72fbc68b40cf816e06ba00cc383003101de312879480e30e049c6405380ce012c0ba816b02ae040c2f7800302c21c0c0478053012a516409582eb159e2a4407e838b019e0542029c00300a603e417295f110aa1eac91b80d701fd014e025817502d6055c0018667021e57c403880530e0e036c03b417580ce05d411380fe82eb0584381808f02ae012c33992a314f620d442a95f101f2025403641038096199c081865902a61a0c08981551fc905ce36e8db30df105be207805a80330c446b34003800600620b5c0031a2905a6001818480a7000c02941678006346a0b2c0031aad05860018a3482bf000cae04157800653ba0aac0032c51054e0018d5e82a3000c824414b800633da0a0c003181104ae0018c728253000c666411b8006337a087c00313b104360018b1881ff000c5aa40fd80062f2a07cc003159103a60018aa481a7000c57b40cd80063262056c00319d5024e0018c52811f000c691408980062a3a03dc003185901de0018a1880e7000c56b40718006279a033c0031a3d015600182732aea3452023d49f018900ee0018bf10ce62fd2011c57b0029003e3d880148013046c069400785ca0bac5504003809601c402a80470012199c371800305d21ca406d8dcc8007002402386670006107442d807728e201c4287850d2002525c02a8023001e21a443787ab0e82022400382db00fa4e14a0f84eb01d1001e0338223051d000e03d807100aa008c00486e3000e196401d800300e601bc94592a1250a16bc45e403b80aa002402386670dc6001c32c803b00e237d415986b301e2063a001c6e30012008c02a8007001e21bc3a08089008e196443492370cce00ec0388e35043a0c6c0828003031d02265388b5305ca0332038c02300aa01c4434800e80e31eac91b8a3715960b9406b8b5680ab011c011800902ee003c437874100aa31d402bcc332bcd0156023800902ee01c2023c00900aa001c004805500ae08740118047001e21bc3a08869108e34846f78d1c80cf2bd47548af080ab002402b821d004601545de92ab168d015602a80090e060ba4b628057043a008c03380890076153c37288690f5648dca1d89f902ca2a02044c05500121c0c17496c500ae087401180ff0076153c97f92ab172d019e02a80090e060ba4b628057043a008c5858b530b16595c4f4886901fe1eac0d140558046005402a82e90292289a02ac00900ae087401180070256011e0078869108e48dc6748b4719ca4bcc754896f18420bac130867f18c9008e02a8089008e099c434923700ce008cb5b82230e5a0c6a011c089158e0024023808900ce008c0e4826710e21d0c433919510de1d041af958d2b8a163c27b8e530a7a023c003807b089222ac0b989cc811f27540a0896280cf2d4cb5b8a6280471ca404980470112023c03380150046099c43492370f5602b45a98ac705ca035e111831b03020a3a056c26710ce465443787410159019e1338867232a21bc3a08869246e161403380adab1a5cfcae240938112011c004870506fe402c047c0932e210226004805502ee19a41c280f9008e289400480470cd201540bb8267070a03e400a87292bd64acc16d80d704c2560202ac00905d2001c0368c332a55011e004805500ae011c1c493db038e3fca023c00900aa015c10e826710de1d0402382e50d2a13dc04482e9000e099c437874105ca1a54afa96b710d21eac2568ce28113507c2c793ab07164e1417f8d970159011e04480550012015c10e826710ce465404780fd008e0b6c80c93850716498c807923d233247342c7866f15de11c4a0f404781fa099c433881110de1d043ce957f04b2052c34a866f04762bbc27b864d283e00ec0038ad50c86163c4b28a7f023e10bc02340fd85d20aec0a5800715dd023e004826710ce465436382372bd60d7c74582db07164e1417480071541022602a800900ae08741338867232a21bc3a086c700b6022456382372bd63a2c4ed942d1529022627a826680ab099c4349237001203dc02a96b716a655a48288359179230ac1ce808e80ab015400480f70cce099c43486e301121ca41c381eb01b64acc5468b53260a06fc46a408981122b1a056c74f282d024eb5b907080470024381826710ce465443492370cce008c174900b01e20dfc03386c71d165adc4e289c680cf275c5a990511409008e011805584720022011c0090dc603f400486670e061b8c01d818f201603c4b6880090dc6001c2b086590d06462c96a8fde801300240568d17015a2b0cb5b8d12801302b468b8009015a344a004c06707021c141ae804b0b6a099c433919510de1d0436380090dc65634af595c50ce63a2c11b82ed05be13440d8805501260e8418e80230e524952049c0ad0faa4c8c40781790a0a162c44e405584ce219c8ca958d0d8e3a2c0d8886f0e82571426880ad0892276c02a831d07424c8c0bc88fb012a2442033c0090096019c04980ad046e0434509872928564aca086c0ad0012012c2c280150e06022404a8f8281270e14044c23700d9019e2248067070a0222033c067015a306c1c8821d0892099c4349237015a4bcc4f280ad0b16) (q (ReplayFast.packedGroup 6 0x5c03687b7133d01c600b80030162005c03682eb186617b2034c067002e0ff403640678006005c024806d00ce2f140588bc7131e19dc6288069011a29d2034c0030e4a048a033c003002e0124036872502fe182c53a8b8701365baa024c01700922d5c036896d00ab073400b806d270e1f7c3a08f352bcd012600b805500da019c0e6806900923e0a034c003002e01b40e6804b0e4a0bac5b793870fb61eac91b80bf01ae2b0c04d8c2880cf005c001804b0e4a01b44cf89a7180a05fc305895d00cb026c4c140558006012c0578055025a301202ac01700aa01b40e68107030a541c9c340558006012c2c58cc1025a162c0258cc119e2005c0018cf90e4a01b45a48999039a041ca4c8c23013646ec55e4049817e4e2200fd47d1b66018402f8fbb1f7e02dc00f805b08823ef200bc003014e51f4001801700aa1bdc13c81130aba01247eb8003002e015413c81130aba012400186f727da36cc7ec805b1fb9015600182790226005c2ae804928fa3eec9f68db31f7a016c7df40538ce64c5201cd0b3216e016c85a4023a266452402d913a8033000480d91370a5a0d0200ac52f19e5003e001801703e62e9c0ae8953022a36d48a5887723ba16f45c6400380a60b84029808f00ce19cc0368003004603fc03d80f902a20e240a586d100c9000e036800f00060b9c07f8015023201ea00ac30900ce0064094400f801e019c00a80ff01ee0c140b5937f043a01a406880cc802b019c007801501a603a401c8072802b019c21480fe801f003c0a0810d002a02240b4808c802b003c04980f7020605aa007c00f0029000e00180670046023c036853901f9000e07f807b011e01b407e86d300aa0e240338003039607242cd405581f206543bb404784820c82022c10102f900fe0f48ef6807717a401d868f291e21542518efe807712a47754025aa5e0824a73400f8e1e003c02a4023801e03e200cc38302620e2c2c1812b06ed005600780f90e0a012c078806d01fe1c1c00195e4801f003c0958583011e019c01f816b002604a2007c03b0e0a00fc0b58383001e19ac04893a9010e066426484c5081631f423d801904c2019ca608e08801f033c01f816b01fe003c00a802308f61af41bd806704c217a47048849106e5062007c03b029200941c1800f032e011c0f181e902b601146be80e502f1011e1c1837906ee09bc35e8e1f02b6008a007c03b029200941c1808b010a003c0ad807102ae011a038c03b02920094045800f02b602141c181c5008a35f406095b2801f003c011810f0155011623d803b0292009401f807102d60e0c0ad8e3b206a071403394dd1afa282420480c50bd23a1402282d30d6202b43248153291e12a4216407181c600ee1c18117025600ec335809101d61cac8908f31014100ee01f816b00ce17a408b812b00fe01c4a7a853701520e2c03a801502f2163c29086bd24fe0dec130945b01fe0c0c01d407581520e2c08b812b00e2027c40f94f500ce01fc23d807529ba4dccaa083a902ce05d427580fb001e1abc35c80ab26ce1922054c07100ce045c095807f07060ddc35e8179004603ec23d858f2a52059a038c11702560e0c39580a900e20de41bb829f0d7a065c0bc81c1004501c608b812b00fe0e0c382838b008a0a7c1b6819700e206dc07a9321002903d6033847b2a82059c36f80f51662124a022c38b00ce04ac1c192010d7a1ac435d830902f2008c23d94dd008a3754aa082d30c92059a08bc07f007e05ac08d810381a2019a07dc09f070653d40bc802329ba4dcc71d84eb005617d4a93872280ff01fc0b240a18122028409593a9013e207c1ff80c502ee005203fc0eb022e1caa01fc03f01ee033a022c38324020de40e28e9c807f00fc012806707061c1409580fb257e163c395815702b6174c0228197010a03141379545003248041bc80ab0d7a1ac481a82c905a605e423d807f02ce054c1a9952902be442201fc3830e0a05240a3812b01f653d495f96bb007e13ac0bc86bd021e040c1bb81d701560f541e9808b041900fe07d81490256027c40f96bb0706031401f83a90b52028435e86bb06220c3c1bc8045053205e479e875c828f052407b811a81f704ac1c18015001e008c03a86b9080e19a405581d711a6185a00ac12b0029038e071870501220e24335812b03324ea42e98087004658b49cb40cf8b0604a2060c10f02f102e65f5899e8093051ca158048812b060c5f5816f020e288a024c0fb17d203ec04a8fdb02aa4c54060879701961b4c1bf81a30e5219ccaf8885510ae214c41a8841232a59c49438e8b266e26841c5864b0092402c36d83eb1b6e50a204ac0fb02aa03043cb80cb06fe4c5400b8729012a268496a824120060e2c1f583e928221bdc05c40958346025407d815501821e5c065872903ce4cdc98a8be90ce617a40678833106a465442a91b32e7e1a3a067d419030617f2060d6cd01f605540d18729019e0d3c36e83e5222203047ed93591aca025a067c0fb02aa005c9ac805f1aca018400e80b524a60f9406786f705623f6a0d1c0fb0e521c14385814702aa50acb66806107de0fac05a80b30ee9051e0a3815501f7041407d419b8c0e08c20cac0ff044603e20c7d017026e41ba0c6c56109321bea08dc5810b06046a0c5c4490a09016e225805a8313113c02d4187889a016a0c2c54700b5) (ReplayFast.packedGroup 6 0x4a408795710032029c2c791dd022100568089523223e0054891400fa7b6002c06f814702864eb40a9805102160b6c004800104fe001443c8eb50ed604d40c98c010052008408a844721da41a489395231f723d0402780cd019200c4567873080170094004800f0176015423a846f0096034c04986ab0d621ab400580f501f619ac07c833509921dac52581b909820a744c484eb043651046ba81610059002e02580d30b6a009402a8475005e11bc23280a7001e09fc9ed881d0546178cb6085db01ba286c015800b0ed6005a005c02f004a00240008005008221b40928f450316002c403404180120004028800504de043c0398111044e37e2015c12d1411002e0058397073e0312007c055029e01040078058802f448c88f8f41223a10dc808400f804a11bc04986af0082029c11a820b041e502c6dc801708ea119410e805104fe02d405980b701aa037434580fd00ce04d46d785e30b62003a012c0510096034c07880930caa1ab4334819e801300940a6962300560024067814101260264a734009804a0534015962300de001412892cb281205a4af19615003a539c03480e5010e00248a790a100ba448a043c0052276427488f805d9e6a089c08880a726b10026002805d1e6a021c84c822700124d62043c677021d01768938171203900ae0a18147274100960a6962303f2033c0a080930e1e1c441978024800b012c02e802b01d604cca0880050001017602e802b0096034c0998093019e50440a3810b088a406c68e405d8056014402580d301e2024c3568087005e039c0ab80a90caa516402e408780a200ac031818901be5b3c02e9719225100ae0158051819e053c049402b8056024402a805105d6441405291011d064d6410180870986067401740a58312061c017924b21fd014602a802b16fe02440538d5b05d602fc02887db014a13dc1e48d5101870724081402b80560156078804a805703b40b782d305aa030c0a68251005605cc88480550caa11040af910080ab43f48828251042600ac93b80a700aa183c2239615024e04a20b9c16f05a6030c0a682510056084c00e82d524ee01f430784472c2a2e0c017868d2276449c80e914f02e314bc094416f81da053412940ed8002012c099800480ab08c4076805482d71a3487f40eb815603aa004c0a70011057e053818102bd05a61288253005657ea0b3c0d30bbd05960c0913481830c24060415f8ce234e20aec0d30bb50536099804a81c30374070814c829f034c0254123829e048c5de414d8206012a001c173000502be0578002802f005c0a64007802e001a0a7c017029d031e0638002813b0274001415982b2000a0adc017153105160a2800280fb005c03e4157802e05c20aac01712ad054e00b869c82a3005ca3a411d802e04720a5c0170479052600b87b4828f005c9be4143802e261a0a0c951000504f6a3080028277005cb314139a336000a099cf6d000504c63f680028177005c05d412d802e45b2094c0171711048e00b8b848237005c76341199b82000a08bce890005045600b88d68223005c5c7410f802e2e4206dc01701b5043600b90a88217005cb004103ac4e000a080d577000503fe00b8f3881fb005c2b840fb98f2000a07cd4af000503d69f4800281e31c0400140eb91ca000a074c559000503968e8800281c71be400140d78dea000a069c7250005034636e8002819f1b6c00140cd802e2852062c0171735030600b83b88163005c59240ad8c96000a055c64f000502a600b82f6814f194400140a18dee000a04fc6ff0005024e37e80028123005c64a408f8216000a021c0031b7a02d4021848704a6192c97c40879b7a02dc447406d811e012c0498017000600bc1a8806d05d6021c04896032c4d02460018559017a0242043c01700060bac01780af21ca02f40e482f7010e589a049c0170006023c025806d005e012451782eb011a02bc87281c92c4e1bdcb6691128123005c036823128c62b0c17196cd2121023e03a801700a201b2046c01706a1022e0248a2e811301244f840858092253203fc01718cd01d6025808500f601d418e807f0079021e37b9112810b000c03d855921ce589a03fc003002e1c94017933126b25b346b2805f28564f8c05e959700c2007400d86f7070602d40598f3904ea04bc2d7884b085501ee00b806c80eb005c1a8802e80e7005c57c84bc807b01244ef402f807a00bc025403d8096000c01e80730ab24cc402f80611f7e006c059812f031d00f60018e6500ea50ac01e855900e500f600b80032856292c9ed81f327f2581cb1591bf036e00f4327821480eb292c3b5942b1f7e405c09c914308ee451a039c00322863db40398fbf0fb2405c09d8a4b20dd01ce09e813920de1dac80b402f802e000c392896d00f601d47df80730dfa1c047b686db00fe440c0178651057a089c088909e80ff005c4c39601282204cc34e91491faa260433b897c80f7005c4ab8d6080eb044c1c4814280e7000c2ac802f2d9a440a017c5b505ca4d64a15805f00c23d1c837801b005e02cc0bd8dc5025e068480b407184624252034c02b2b3209c430740678006005c1c095992a7a0eea02ac01700fa0642024c04b006b012402a8b570006005c5e6806d00ce345c0588d1d006a3482033c01702c601b202ac06712da005c02a806c80cf0124033806900e2)))) (q (q (ReplayFast.packedGroup 5 0x4cf41a54027800a3f6a012cb79131e02c2011c07b0096001c068810126620bacb668fb6801f003c01182270291008e0079463029100869ed82a72a3611947899091211a1f9c847401f870201da000c1450001007608e80008037035c000401981420002008c08b007a089c00840178092273200ac015015650aa00ac04b019e0404a154011802e012401e807b1d3627fa007c2eb00f50036a15933d00174f6c38b8ff2800f023400040058002044c08e827f000a01ec02580a905ce002c01a8006801709fc063935900be01846b28657003a02d413b400784621a147ca400580f600145f482e304fe012c003933705865034b38400780022fa408e80ad0152014c06397152235001600089a1000a0b8c08e931525aa3a5483c804b10a6072406980c7232a4de49f18db324a10016171827f266e0b0ca069412800300140258139000203a40068105003201e49f792050eda003c9328db3285605640598011005e04bc3168023002a001c005805b02d5005600080e92856499400281390eda4d64082827f002a098c77b8095266d0066025800101d2006c02f400d8096000407480192662000407480050272195430d8d651f2e4d6403c92651b6600347de8fbb201200ba00cc04b000203a40698131001d005e01a8a36802b001418e90131f763d0c6ef906a802300140688dab061202cc07f93e0801f0014068806100be02d4059801d0036093c0978dab01820d0a002c4810009002e80a906d026e3ef2004d4670461001e118803702aa422a002c04b0002034c07480050226001c0988009001625b46b28f97044e267a005c005022600247bc800b0112047c03f839519f1002e0048001000e03a4069818d000a044c7dc80fd0ed9002600380d30262001498a80cb266e00f41fe811a800f0004002800701962684074808326b209540908d33012e0a8c7ed40078002001408980e9003d001600080e901a636cca1593592d9a01849328d6500be565c99885e1032629a405a80fd007e00741c1898904ea3d1404b8123004e256a000c0050002012c23a80f0800b012c09e80f0800301440258005000203841344001800a0024054814d00024414a3d815b000e05a40b24001805e0014005818900c600048948bed02b900060788005029a004482f80430001002e850818900c64274926909a800b053402580f1014e0014069858f0bb50016004823101520014005814b2116593457d810c80170024054800523ba001c845822514d900260a6802500a200240058143028e042c06f8153275a4f6c0078017002a183c358830f0126027c0a880a72dc9005e012846500a900560008005002a) (q (ReplayFast.packedGroup 4 0x2c52015c0290006006403d82eb0c36004c32a95dd0052000c00c804b0c36004c054810b1d62045c01e40298ce22d4a013c6550005008e008804a8027000c0078b4f014e000429f401185c61b3c33b8e9520f2214c0e48167232a393a007c07b16ae0bac79a803d00f62a441c78b1116a6004c01d8b3c801b029c001400b8006006400d80a727c6012a004c04b00321ee491b87410fb61a541e484f70185000e00189a7000e000c004807b0096003405781550152002c4ae80d112da00141118e9b212a260c92780d906120274095804503360202006c0090cd2001c068804b02024cf2004c04b001a0024001896d01a601ec00789bf01de00444c1896705ce08a411f89c08023034c13f83890cd609ac2448100801f034c0068009000625b400781a900c9003e001896d00120034069800f01de182c4c1400f8006258417380a9006e01c2006c07b05d6012c001801d0202109405c96cd221d002604280038046000c00380d1009604040048027001a003a005c709267900260118003020e001c068804b0202002405e8a2300662ca40364009800e034402580d301c604040118105013600240e98010801303dc74c813b0baa0022001c04b000e034408080d3004604146b2800328fa4fb403a8039006600f4a3e942b27b602f40058a6914c2) (ReplayFast.packedGroup 3 0x6c004807b0cee003c1118a7505d603cc1c5838f0b060424544400980f619dc367938100122b0c5e28c2905c60c2400a80f2801301ec001800d05d6006403d86770d9e4e0400480330096160c18d90e5002204140e4813f1511006e03d8cc7156e000c00682e30446265400c802900d641e200ac5830099004e007807b0c36538c41a885500ad003e0078025002600340478b78802701ec0128003002a02b4175801900262dfc79a8028802b2ca4025800f004a2de400a8003003600642f14029ad9a396488c402580060094053802a804b00a4001801900f60bac025861b001e2df4012944700220e3c5838a6b0146))) (q (ReplayFast.packedGroup 2 0xc000804a801305b402440058012001400b800980122b2c004807d0152000c009861b001e088c0058231137e009c0108118801319dc007807b00120c0c1ca80468013003403d800900222a240018019004500460a7807b0cee004c30d95750462518c05482eb212d0036a46807a801319dc009861b001e) (q (ReplayFast.packedGroup 1 0x3442001c07b0016001c00e8009000a004c0018a4d0c36263c1c5838f003e280a001c61b0006009c9718d17001a263c1c5810901b500362c18cc68003) (ReplayFast.packedGroup 0 0x3d8001011e000c005800f02c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39155 : (runProg 6 (evenMask 217) (s39155,get4 s39155 0) p39155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h42 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s39155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R Z7236 u52 52),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z4971,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5514,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6362 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z271,Z3883,(R Z7502 u28 28),Z271⟩,⟨Z1077,(R Z5221 u127 127),Z1077,Z1077⟩,⟨Z1888,Z5627,Z1888,Z1888⟩,⟨Z2851,Z6598,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z431 65),(R Z4465 u127 127),(R Z7690 u28 28),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5318 u90 90) u107 107),Z1235,Z1235⟩,⟨(R u56 Z2047 56),(R (R (R Z5764 u42 42) u106 106) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3123,Z6928,Z3123,Z3123⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4812 u76 76) u127 127),Z7839,(R u46 Z670 46)⟩,⟨(R u126 Z1535 126),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6092,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3449,Z7061,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,Z7258,(R u65 Z28 65)⟩,⟨Z869,(R Z5001 u127 127),Z869,Z869⟩,⟨Z1754,(R Z5541 u127 127),Z1754,Z1754⟩,⟨(R Z2635 u52 52),Z6424,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4107 u117 117),(R Z7527 u28 28),(R u7 Z305 7)⟩,⟨Z1114,Z5242,Z1114,Z1114⟩,⟨Z1928,(R Z5662 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z6680,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z514,(R (R Z4564 u42 42) u106 106),(R Z7736 u28 28),Z514⟩,⟨(R Z1363 u28 28),(R Z5344 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),Z6962,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4863 u42 42) u76 76) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z5435,Z1574,Z1574⟩,⟨Z2426,(R Z6162 u52 52),Z2426,Z2426⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,Z7337,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z926 20),(R Z5032 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1814 u67 67),(R Z5568 u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2661,Z6484,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),(R Z4260 u90 90),(R Z7589 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R Z5270 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u110 110),(R (R (R Z5708 u42 42) u106 106) u107 107),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6886,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4659 u117 117),(R Z7758 u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1387,(R Z5365 u90 90),Z1387,Z1387⟩,⟨Z2248,Z5823,Z2248,Z2248⟩,⟨Z3335,(R Z6992 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,(R (R Z5465 u42 42) u106 106),Z1614,Z1614⟩,⟨Z2463,(R Z6228 u52 52),Z2463,Z2463⟩,⟨Z3575,(R Z7133 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3835,Z7437,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1023,(R Z5197 u90 90),Z1023,Z1023⟩,⟨Z1852,Z5600,Z1852,Z1852⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6548 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4387 u107 107),(R Z7632 u52 52),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u56 Z1191 56),Z5290,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2007 71),(R Z5739 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6905,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z644,(R Z4778 u76 76),(R Z7780 u52 52),Z644⟩,⟨Z1461,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5868 u127 127),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3413,Z7022,Z3413,Z3413⟩⟩,⟨⟨Z787,(R (R Z4943 u90 90) u107 107),Z787,Z787⟩,⟨Z1651,Z5483,Z1651,Z1651⟩,⟨(R Z2504 u110 110),Z6292,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3619,Z7169,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,Z7241,(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z4978 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,Z6376,Z2598,Z2598⟩⟩,⟨⟨Z289,(R Z3973 u76 76),(R Z7510 u52 52),Z289⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5225 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1898,Z5632,Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),Z6628,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z461,(R (R Z4475 u42 42) u106 106),(R Z7696 u28 28),Z461⟩,⟨(R u121 Z1274 121),(R (R Z5323 u90 90) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,(R (R Z5769 u42 42) u106 106),Z2058,Z2058⟩,⟨(R u126 Z3197 126),Z6935,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z681,(R (R (R Z4828 u42 42) u76 76) u106 106),(R Z7849 u52 52),Z681⟩,⟨(R u126 Z1546 126),(R Z5422 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6114,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R Z7276 u52 52),(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z5012 u42 42) u106 106) u107 107),Z882,Z882⟩,⟨(R Z1762 u106 106),(R (R Z5545 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2644,Z6440,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z310 7),Z4211,Z7531,(R u7 Z310 7)⟩,⟨Z1126,Z5247,Z1126,Z1126⟩,⟨(R u46 Z1935 46),(R (R Z5666 u42 42) u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2953 121),Z6692,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z519,(R (R Z4571 u42 42) u106 106),(R Z7741 u28 28),Z519⟩,⟨Z1369,(R (R Z5348 u90 90) u117 117),Z1369,Z1369⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5794 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3306 126),Z6974,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4870 u76 76) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1582,(R Z5439 u117 117),Z1582,Z1582⟩,⟨(R (R Z2448 u107 107) u127 127),Z6172,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3527,Z7102,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R Z7358 u28 28),(R u65 Z68 65)⟩,⟨Z958,(R Z5041 u127 127),Z958,Z958⟩,⟨Z1818,(R Z5576 u127 127),Z1818,Z1818⟩,⟨Z2665,Z6500,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4275 u42 42) u90 90) u106 106),(R Z7593 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z5275 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u110 110),(R (R Z5712 u42 42) u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),Z6890,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,(R (R Z4719 u117 117) u127 127),(R Z7762 u28 28),Z620⟩,⟨Z1391,(R (R (R (R Z5373 u42 42) u90 90) u106 106) u107 107),Z1391,Z1391⟩,⟨Z2252,(R Z5831 u127 127),Z2252,Z2252⟩,⟨Z3373,(R Z6997 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z758,Z4925,Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5469 u42 42) u106 106) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6244,Z2472,Z2472⟩,⟨Z3594,Z7137,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R Z7444 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5201 u90 90),Z1044,Z1044⟩,⟨(R u68 Z1857 68),(R (R Z5609 u42 42) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u126 Z2816 126),(R Z6560 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,(R Z4407 u117 117),Z7639,Z387⟩,⟨(R u20 Z1199 20),(R Z5299 u117 117),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2016 71),(R (R Z5749 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6911,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z650,(R (R Z4785 u76 76) u90 90),(R Z7792 u52 52),Z650⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5392 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),Z6036,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,Z7026,Z3424,Z3424⟩⟩,⟨⟨Z799,(R (R Z4951 u90 90) u127 127),Z799,Z799⟩,⟨Z1655,(R Z5495 u117 117),Z1655,Z1655⟩,⟨(R u57 Z2512 57),Z6308,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,(R Z7186 u52 52),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R Z7248 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4983,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u42 42),Z5525,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2607,Z6392,Z2607,Z2607⟩⟩,⟨⟨Z293,(R (R Z4035 u76 76) u117 117),Z7517,Z293⟩,⟨Z1103,(R Z5234 u127 127),Z1103,Z1103⟩,⟨Z1919,(R Z5639 u117 117),Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6646 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4529,(R Z7716 u52 52),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 Z1280 121),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,(R (R Z5774 u42 42) u106 106),Z2071,Z2071⟩,⟨(R u126 Z3203 126),(R Z6944 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z692,(R (R (R Z4839 u42 42) u76 76) u106 106),Z692,Z692⟩,⟨Z1558,Z5426,Z1558,Z1558⟩,⟨Z2402,Z6126,Z2402,Z2402⟩,⟨Z3501,Z7082,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R Z7292 u52 52),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5016 u42 42) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1773,(R Z5551 u107 107),Z1773,Z1773⟩,⟨Z2649,(R Z6456 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z4224,(R Z7537 u52 52),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5254 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1951,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6700,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4584 u42 42) u106 106),(R (R Z7746 u28 28) u52 52),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1374,(R (R Z5354 u90 90) u107 107),Z1374,Z1374⟩,⟨Z2200,(R (R Z5803 u107 107) u117 117),Z2200,Z2200⟩,⟨Z3320,Z6978,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z725 7),(R Z4878 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,(R (R Z5444 u42 42) u106 106),Z1591,Z1591⟩,⟨(R (R Z2452 u107 107) u127 127),Z6188,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3534,(R Z7118 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,Z7394,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5050 u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1829,(R (R Z5583 u117 117) u127 127),Z1829,Z1829⟩,⟨Z2706,Z6518,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z343 7),Z4316,Z7597,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5279 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R Z5719 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z6894,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z626,(R Z4746 u76 76),(R Z7767 u28 28),Z626⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5377 u42 42) u90 90) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2262,(R Z5846 u127 127),Z2262,Z2262⟩,⟨Z3380,Z7005,Z3380,Z3380⟩⟩,⟨⟨Z773,Z4929,Z773,Z773⟩,⟨Z1640,(R Z5474 u107 107),Z1640,Z1640⟩,⟨Z2489,Z6260,Z2489,Z2489⟩,⟨Z3610,(R Z7143 u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R Z7450 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R Z5207 u90 90) u127 127),Z1054,Z1054⟩,⟨Z1861,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1861,Z1861⟩,⟨(R u56 Z2826 56),Z6572,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4429 u42 42) u106 106),(R (R Z7650 u28 28) u52 52),(R u65 Z415 65)⟩,⟨Z1210,(R Z5306 u127 127),Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z6919,Z3107,Z3107⟩⟩,⟨⟨Z654,(R (R Z4792 u76 76) u90 90),(R Z7813 u52 52),Z654⟩,⟨Z1487,(R Z5397 u90 90),Z1487,Z1487⟩,⟨(R Z2321 u61 61),Z6052,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,Z7035,Z3430,Z3430⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4956 u42 42) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,(R Z5504 u117 117),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6328,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7205 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R Z7253 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,Z5534,Z1741,Z1741⟩,⟨Z2612,Z6408,Z2612,Z2612⟩⟩,⟨⟨Z297,Z4073,(R Z7522 u28 28),Z297⟩,⟨Z1108,(R Z5238 u107 107),Z1108,Z1108⟩,⟨(R Z1923 u117 117),(R Z5652 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),Z6660,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4553 u42 42) u106 106) u107 107),Z7729,(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5338 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2079 u120 120),(R (R (R Z5779 u42 42) u106 106) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6953,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R (R Z4859 u42 42) u76 76) u106 106) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1566,Z5431,Z1566,Z1566⟩,⟨Z2415,Z6148,Z2415,Z2415⟩,⟨Z3509,Z7086,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,Z7303,(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5023 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1791,Z5561,Z1791,Z1791⟩,⟨Z2656,Z6472,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R Z7562 u52 52),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),Z5260,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,(R Z5701 u127 127),Z1960,Z1960⟩,⟨(R u121 Z2961 121),(R Z6710 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z550,(R Z4599 u107 107),(R (R Z7752 u28 28) u52 52),Z550⟩,⟨Z1379,(R Z5361 u90 90),Z1379,Z1379⟩,⟨Z2212,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2212,Z2212⟩,⟨Z3324,Z6985,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z740 71),(R Z4884 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u127 127),Z5459,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u46 Z2456 46),Z6212,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3568,(R Z7128 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3829,(R Z7421 u52 52),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5193 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u68 Z1848 68),Z5591,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6536 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4371,(R Z7603 u52 52),(R u71 Z363 71)⟩,⟨Z1177,(R (R Z5284 u107 107) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1993 7),(R Z5728 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z632,(R Z4772 u76 76),Z7772,Z632⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5382 u90 90) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2285,(R Z5853 u117 117),Z2285,Z2285⟩,⟨Z3386,Z7017,Z3386,Z3386⟩⟩,⟨⟨Z779,Z4935,Z779,Z779⟩,⟨Z1644,(R Z5479 u107 107),Z1644,Z1644⟩,⟨Z2500,Z6276,Z2500,Z2500⟩,⟨Z3614,(R Z7156 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7481 u52 52),Z267⟩,⟨(R Z1073 u117 117),Z5214,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1865,(R Z5618 u107 107),Z1865,Z1865⟩,⟨(R u56 Z2834 56),Z6588,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4437,Z7674,(R u65 Z424 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5313 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2031,(R (R (R (R Z5760 u42 42) u106 106) u107 107) u127 127),Z2031,Z2031⟩,⟨Z3118,Z6923,Z3118,Z3118⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4803 u42 42) u76 76) u106 106),Z7829,(R u46 Z661 46)⟩,⟨Z1497,(R Z5403 u90 90),Z1497,Z1497⟩,⟨(R Z2342 u110 110),(R Z6064 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3443,(R Z7043 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z810 u76 76),(R Z4965 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),Z5510,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z6344 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7214,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7238 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z825 1),Z4973,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5515,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6368,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z272,Z3884,Z7504,Z272⟩,⟨Z1079,Z5222,Z1079,Z1079⟩,⟨Z1893,(R Z5628 u117 117),Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6600,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,(R Z4467 u127 127),(R Z7692 u28 28),Z436⟩,⟨(R u57 Z1239 57),(R Z5319 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2049 56),(R (R Z5766 u42 42) u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6929,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4816 u42 42) u76 76) u106 106),(R Z7844 u52 52),(R Z673 u30 30)⟩,⟨(R u126 Z1536 126),Z5419,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6100,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3458,Z7064,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,Z7260,(R u65 Z29 65)⟩,⟨(R u20 Z875 20),(R (R Z5002 u42 42) u106 106),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1757,(R (R (R Z5542 u42 42) u106 106) u107 107),Z1757,Z1757⟩,⟨(R Z2638 u52 52),Z6428,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4119 u127 127),(R Z7528 u28 28),(R u7 Z306 7)⟩,⟨Z1123,(R Z5243 u117 117),Z1123,Z1123⟩,⟨(R u46 Z1929 46),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2950 121),(R Z6682 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z515,(R (R Z4565 u42 42) u106 106),(R Z7737 u28 28),Z515⟩,⟨(R Z1364 u28 28),(R Z5345 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2095 57),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6965,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4864 u42 42) u76 76) u106 106) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1577,Z5436,Z1577,Z1577⟩,⟨Z2427,(R Z6164 u52 52),Z2427,Z2427⟩,⟨Z3522,(R Z7097 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R Z7341 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨Z943,(R Z5035 u127 127),Z943,Z943⟩,⟨(R (R Z1815 u67 67) u107 107),Z5570,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2662,Z6492,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z332 71),(R Z4263 u90 90),(R Z7590 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5271 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u110 110),(R (R Z5709 u42 42) u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6887,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,(R Z4671 u127 127),(R Z7759 u28 28),Z599⟩,⟨Z1388,(R Z5367 u90 90),Z1388,Z1388⟩,⟨Z2249,(R Z5824 u117 117),Z2249,Z2249⟩,⟨Z3337,(R Z6993 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z749 71),(R Z4921 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5466 u42 42) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2465 46),Z6232,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3589,(R Z7134 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3837,Z7439,(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1030,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1030,Z1030⟩,⟨(R u68 Z1853 68),Z5601,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6550 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4392,(R Z7633 u28 28),(R u71 Z368 71)⟩,⟨(R u20 Z1193 20),Z5292,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2010 71),(R Z5743 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨Z646,(R Z4779 u76 76),Z7787,Z646⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5389 u90 90) u107 107) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z5871 u117 117) u127 127),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3415,Z7023,Z3415,Z3415⟩⟩,⟨⟨Z788,(R Z4944 u90 90),Z788,Z788⟩,⟨Z1652,(R Z5484 u117 117),Z1652,Z1652⟩,⟨(R Z2506 u110 110),Z6296,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3620,(R Z7170 u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7243,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4979,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5520 u127 127),Z1712,Z1712⟩,⟨Z2599,Z6380,Z2599,Z2599⟩⟩,⟨⟨Z290,(R Z3975 u76 76),(R Z7512 u28 28),Z290⟩,⟨(R (R Z1100 u30 30) u54 54),Z5227,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,Z5633,Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),Z6632,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z462 u42 42),Z4483,Z7701,(R Z462 u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z5326 u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,(R (R (R Z5770 u42 42) u106 106) u117 117),Z2061,Z2061⟩,⟨(R u126 Z3199 126),(R Z6936 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z683,(R Z4832 u76 76),(R Z7851 u52 52),Z683⟩,⟨Z1553,Z5423,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6116,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3472,Z7075,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R Z7281 u52 52),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5013 u42 42) u106 106),Z897,Z897⟩,⟨(R Z1763 u106 106),(R (R (R Z5547 u42 42) u106 106) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2645,(R Z6444 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4213 u42 42) u106 106),Z7532,(R u7 Z312 7)⟩,⟨Z1127,(R (R Z5248 u42 42) u106 106),Z1127,Z1127⟩,⟨Z1937,(R (R Z5667 u42 42) u106 106),Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z6694 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z531,(R (R (R Z4573 u42 42) u106 106) u117 117),(R Z7742 u28 28),Z531⟩,⟨Z1370,(R Z5350 u90 90),Z1370,Z1370⟩,⟨Z2194,(R Z5796 u107 107),Z2194,Z2194⟩,⟨(R (R Z3315 u120 120) u127 127),Z6975,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4871 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨(R Z2449 u107 107),Z6176,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3528,Z7103,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R Z7368 u52 52),(R u65 Z69 65)⟩,⟨Z961,(R Z5043 u117 117),Z961,Z961⟩,⟨Z1819,(R Z5577 u117 117),Z1819,Z1819⟩,⟨Z2694,Z6508,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4276 u42 42) u90 90) u106 106),(R Z7594 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R (R (R Z5713 u42 42) u106 106) u117 117),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z6891 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z621,(R (R Z4735 u76 76) u90 90),(R Z7763 u28 28),Z621⟩,⟨Z1392,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1392,Z1392⟩,⟨Z2259,(R Z5833 u117 117),Z2259,Z2259⟩,⟨Z3375,(R (R Z6999 u28 28) u52 52),Z3375,Z3375⟩⟩,⟨⟨Z765,Z4926,Z765,Z765⟩,⟨Z1635,(R (R Z5471 u42 42) u106 106),Z1635,Z1635⟩,⟨Z2485,Z6248,Z2485,Z2485⟩,⟨Z3596,Z7138,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R Z7445 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5202 u90 90),Z1046,Z1046⟩,⟨Z1858,(R (R Z5610 u42 42) u106 106),Z1858,Z1858⟩,⟨(R u126 Z2818 126),(R (R Z6562 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u117 117),(R Z7641 u52 52),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5301,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2018 71),(R Z5752 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6915 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z651,(R (R Z4787 u76 76) u90 90),(R Z7794 u52 52),Z651⟩,⟨Z1475,(R (R Z5393 u90 90) u117 117),Z1475,Z1475⟩,⟨(R u46 Z2304 46),Z6040,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3425,(R Z7029 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z800,Z4952,Z800,Z800⟩,⟨Z1656,(R Z5498 u127 127),Z1656,Z1656⟩,⟨(R u57 Z2518 57),(R Z6312 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3637,Z7189,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R Z7249 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4985,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5528 u117 117),Z1735,Z1735⟩,⟨Z2608,(R Z6394 u52 52),Z2608,Z2608⟩⟩,⟨⟨Z294,(R (R Z4036 u76 76) u117 117),Z7518,Z294⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨(R Z1920 u117 117),(R Z5642 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6648 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4539 u117 117),(R Z7725 u52 52),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1282 u90 90),(R Z5332 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2074,(R (R (R Z5775 u42 42) u106 106) u117 117),Z2074,Z2074⟩,⟨(R u126 Z3204 126),Z6948,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4840 u76 76) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1559,(R Z5427 u117 117),Z1559,Z1559⟩,⟨Z2404,(R Z6130 u28 28),Z2404,Z2404⟩,⟨Z3503,Z7083,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,Z7294,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5017 u42 42) u106 106) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,(R (R Z5558 u107 107) u127 127),Z1787,Z1787⟩,⟨Z2651,Z6460,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z4231,(R Z7544 u52 52),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),Z5256,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,(R Z5683 u117 117),Z1954,Z1954⟩,⟨(R u121 Z2958 121),(R Z6702 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z4587 u42 42) u106 106) u127 127),(R Z7747 u28 28),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1375,(R Z5355 u90 90),Z1375,Z1375⟩,⟨Z2207,(R (R Z5807 u107 107) u117 117),Z2207,Z2207⟩,⟨Z3321,Z6979,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4879 u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R Z5453 u127 127),Z1600,Z1600⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6196 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3563,Z7119,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R Z7401 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5052 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1845,(R Z5586 u127 127),Z1845,Z1845⟩,⟨(R (R Z2714 u84 84) u120 120),Z6524,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4328,Z7598,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5280 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z5720 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6895,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z628,(R (R Z4750 u76 76) u127 127),(R (R Z7768 u28 28) u52 52),Z628⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5378 u42 42) u90 90) u106 106) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2263 u42 42),(R Z5848 u117 117),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3382,(R Z7007 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨Z1641,(R Z5475 u107 107),Z1641,Z1641⟩,⟨Z2490,Z6264,Z2490,Z2490⟩,⟨Z3611,Z7146,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R (R Z7451 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z5210,Z1060,Z1060⟩,⟨(R u68 Z1862 68),(R (R Z5615 u42 42) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 Z2827 56),Z6576,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4431 u42 42) u106 106),(R Z7651 u28 28),(R u65 Z418 65)⟩,⟨Z1222,(R Z5308 u117 117),Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R (R (R Z5756 u42 42) u106 106) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3114,Z6920,Z3114,Z3114⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4793 u76 76) u90 90),Z7822,(R u46 Z656 46)⟩,⟨Z1490,(R (R Z5399 u90 90) u117 117),Z1490,Z1490⟩,⟨Z2332,Z6056,Z2332,Z2332⟩,⟨Z3434,Z7039,Z3434,Z3434⟩⟩,⟨⟨(R Z807 u76 76),(R Z4957 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1663 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6332,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7206,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3727,(R (R Z7255 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z859,(R Z4990 u127 127),Z859,Z859⟩,⟨Z1744,Z5536,Z1744,Z1744⟩,⟨Z2613,(R Z6410 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z298,(R (R Z4083 u42 42) u106 106),(R Z7523 u28 28),Z298⟩,⟨Z1109,Z5239,Z1109,Z1109⟩,⟨Z1924,(R (R Z5653 u42 42) u106 106),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6664,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R (R (R Z4555 u42 42) u106 106) u107 107),(R Z7732 u52 52),Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5339 u90 90) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),(R (R Z5781 u42 42) u106 106),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3231,Z6955,Z3231,Z3231⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4860 u42 42) u76 76) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1568,Z5432,Z1568,Z1568⟩,⟨Z2418,Z6150,Z2418,Z2418⟩,⟨Z3510,Z7087,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R Z7305 u52 52),(R u1 Z45 1)⟩,⟨Z917,(R Z5024 u107 107),Z917,Z917⟩,⟨Z1794,(R Z5562 u117 117),Z1794,Z1794⟩,⟨Z2657,Z6476,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),(R Z4251 u127 127),(R Z7568 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,(R Z5703 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z6712 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z553,(R (R Z4607 u107 107) u117 117),(R Z7753 u28 28),Z553⟩,⟨Z1381,(R (R Z5362 u90 90) u127 127),Z1381,Z1381⟩,⟨Z2214,Z5817,Z2214,Z2214⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4888 u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1604 u127 127),(R Z5460 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u46 Z2458 46),Z6216,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3569,(R Z7129 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3830,Z7428,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z5194 u90 90),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨Z1849,(R Z5594 u117 117),Z1849,Z1849⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6538 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4380,Z7608,(R u71 Z364 71)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z5731 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6899 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z635,(R Z4773 u76 76),(R Z7774 u52 52),Z635⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5383 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5856 u127 127),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3388,Z7019,Z3388,Z3388⟩⟩,⟨⟨Z780,(R Z4939 u90 90),Z780,Z780⟩,⟨Z1646,(R (R Z5480 u107 107) u127 127),Z1646,Z1646⟩,⟨(R Z2501 u110 110),Z6280,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3615,Z7158,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z268,Z3880,(R Z7484 u52 52),Z268⟩,⟨(R Z1074 u117 117),Z5215,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1871,(R (R Z5624 u107 107) u127 127),Z1871,Z1871⟩,⟨Z2836,Z6592,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),Z4445,(R Z7680 u52 52),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),(R Z5314 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2038 56),(R (R Z5761 u42 42) u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3119,Z6924,Z3119,Z3119⟩⟩,⟨⟨Z663,(R (R Z4804 u76 76) u107 107),(R Z7832 u52 52),Z663⟩,⟨Z1498,(R Z5406 u90 90),Z1498,Z1498⟩,⟨(R Z2344 u110 110),Z6068,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3445,Z7044,Z3445,Z3445⟩⟩,⟨⟨Z811,Z4966,Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5511 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6348,Z2560,Z2560⟩,⟨Z3661,(R Z7217 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,Z7239,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z4975 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5516,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2590,Z6372,Z2590,Z2590⟩⟩,⟨⟨Z287,Z3886,Z7507,Z287⟩,⟨Z1082,Z5223,Z1082,Z1082⟩,⟨Z1894,Z5630,Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6608,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4472,(R Z7693 u28 28),Z440⟩,⟨(R u57 Z1242 57),(R Z5320 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,(R (R (R Z5767 u42 42) u106 106) u127 127),Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6930 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z679,(R Z4818 u76 76),Z7845,Z679⟩,⟨(R u126 Z1541 126),Z5420,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6108,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3469,Z7068,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3749,Z7261,(R u65 Z30 65)⟩,⟨(R u20 Z877 20),(R Z5008 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1759 u106 106),(R (R Z5543 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2640,Z6432,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z308 7),(R Z4189 u90 90),(R (R Z7529 u28 28) u52 52),(R u7 Z308 7)⟩,⟨Z1124,Z5245,Z1124,Z1124⟩,⟨Z1931,(R (R Z5664 u42 42) u106 106),Z1931,Z1931⟩,⟨(R u121 Z2951 121),(R Z6684 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z517,(R (R Z4567 u42 42) u106 106),(R (R Z7739 u28 28) u52 52),Z517⟩,⟨(R Z1365 u28 28),(R Z5346 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5789 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),Z6968,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4866 u42 42) u76 76) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1580,Z5437,Z1580,Z1580⟩,⟨Z2429,Z6166,Z2429,Z2429⟩,⟨Z3524,Z7098,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,Z7342,(R u65 Z66 65)⟩,⟨Z954,Z5036,Z954,Z954⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5571 u127 127),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2663,(R Z6494 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4264 u90 90),(R Z7591 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5272 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u110 110),(R (R Z5710 u42 42) u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨Z609,(R Z4679 u117 117),(R Z7760 u28 28),Z609⟩,⟨Z1389,(R Z5371 u90 90),Z1389,Z1389⟩,⟨Z2250,Z5826,Z2250,Z2250⟩,⟨Z3341,(R Z6995 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),Z4922,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5467 u42 42) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2467 46),Z6236,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3591,(R (R Z7135 u28 28) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7440,Z194⟩,⟨Z1032,(R (R Z5199 u90 90) u107 107),Z1032,Z1032⟩,⟨(R u68 Z1854 68),(R Z5607 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6552 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4393,Z7635,(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5294 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u71 Z2012 71),(R Z5746 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6908,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R (R Z4780 u76 76) u117 117),(R Z7789 u52 52),Z647⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5390 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩,⟨⟨Z794,(R Z4946 u90 90),Z794,Z794⟩,⟨Z1653,(R Z5487 u127 127),Z1653,Z1653⟩,⟨Z2507,Z6300,Z2507,Z2507⟩,⟨Z3632,(R Z7172 u52 52),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,Z7244,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4981 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,Z5521,Z1715,Z1715⟩,⟨Z2602,Z6384,Z2602,Z2602⟩⟩,⟨⟨Z291,(R (R (R Z4011 u42 42) u76 76) u106 106),Z7514,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5231 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1902,(R Z5634 u117 117),Z1902,Z1902⟩,⟨(R u56 Z2888 56),Z6636,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z465 u42 42),(R (R Z4515 u42 42) u106 106),(R Z7703 u52 52),(R Z465 u42 42)⟩,⟨(R u121 Z1277 121),(R Z5327 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,(R (R Z5772 u42 42) u106 106),Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z6939,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z686,(R Z4833 u76 76),Z686,Z686⟩,⟨Z1554,Z5424,Z1554,Z1554⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6120,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3475,Z7078,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3754,(R Z7285 u52 52),(R (R u65 Z34 65) u67 67)⟩,⟨Z909,(R (R Z5014 u42 42) u106 106),Z909,Z909⟩,⟨(R Z1764 u106 106),(R (R Z5549 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2646,Z6448,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4215 u42 42) u106 106),Z7534,(R u7 Z315 7)⟩,⟨Z1128,Z5250,Z1128,Z1128⟩,⟨(R u46 Z1939 46),(R (R (R Z5668 u42 42) u106 106) u117 117),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2955 121),(R Z6696 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4575 u42 42) u106 106) u117 117),(R Z7743 u28 28),(R (R Z540 u67 67) u76 76)⟩,⟨Z1372,(R Z5352 u90 90),Z1372,Z1372⟩,⟨Z2196,(R (R Z5801 u107 107) u127 127),Z2196,Z2196⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R Z5442 u127 127),Z1585,Z1585⟩,⟨(R (R Z2450 u107 107) u127 127),Z6178,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3530,Z7107,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R Z7381 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5046 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1820,(R Z5580 u127 127),Z1820,Z1820⟩,⟨Z2695,Z6512,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u90 90) u127 127),(R (R Z7595 u28 28) u52 52),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5277 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R (R Z5715 u42 42) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z623,(R (R (R Z4741 u42 42) u76 76) u106 106),(R (R Z7764 u28 28) u52 52),Z623⟩,⟨Z1393,(R (R (R Z5375 u42 42) u90 90) u106 106),Z1393,Z1393⟩,⟨Z2260,(R (R Z5834 u117 117) u127 127),Z2260,Z2260⟩,⟨Z3376,(R Z7000 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z770,(R (R Z4927 u42 42) u106 106),Z770,Z770⟩,⟨Z1637,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1637,Z1637⟩,⟨Z2487,Z6252,Z2487,Z2487⟩,⟨Z3608,Z7140,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R Z7446 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5203 u90 90),Z1049,Z1049⟩,⟨(R u68 Z1859 68),(R (R Z5611 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6564 u28 28) u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4425,(R Z7643 u28 28),(R u1 Z392 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5302 u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2019 71),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3102,Z6916,Z3102,Z3102⟩⟩,⟨⟨Z652,(R (R (R (R Z4789 u42 42) u76 76) u90 90) u106 106),(R Z7801 u52 52),Z652⟩,⟨Z1484,(R Z5395 u90 90),Z1484,Z1484⟩,⟨Z2306,Z6044,Z2306,Z2306⟩,⟨Z3427,(R Z7032 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z804,Z4953,Z804,Z804⟩,⟨Z1657,(R Z5499 u117 117),Z1657,Z1657⟩,⟨(R u57 Z2525 57),Z6316,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3641,(R Z7192 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R Z7250 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4986,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u42 42),(R Z5531 u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2610,Z6400,Z2610,Z2610⟩⟩,⟨⟨Z295,Z4067,(R Z7520 u52 52),Z295⟩,⟨Z1106,Z5236,Z1106,Z1106⟩,⟨(R Z1921 u117 117),(R Z5646 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6652,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4548,Z7726,(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5334 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R (R Z5777 u42 42) u106 106),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),(R Z6949 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z4849 u42 42) u76 76) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1560,Z5429,Z1560,Z1560⟩,⟨Z2407,(R Z6132 u28 28),Z2407,Z2407⟩,⟨Z3505,Z7084,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R Z7297 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5019 u42 42) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z5559,Z1788,Z1788⟩,⟨Z2652,Z6464,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),(R Z7550 u52 52),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5257 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R Z5689 u117 117),Z1956,Z1956⟩,⟨(R u121 Z2959 121),(R Z6704 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4591 u107 107),(R Z7750 u28 28),(R (R Z545 u67 67) u107 107)⟩,⟨Z1376,(R Z5356 u90 90),Z1376,Z1376⟩,⟨Z2209,(R (R Z5810 u107 107) u127 127),Z2209,Z2209⟩,⟨Z3322,(R Z6980 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4882 u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u127 127),(R (R Z5454 u42 42) u106 106),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨Z3564,Z7124,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R Z7409 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u67 67),(R (R Z5053 u117 117) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1846,Z5587,Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6526 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4340,Z7600,(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R (R Z5721 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6896,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z629,(R (R Z4768 u76 76) u90 90),Z7769,Z629⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5380 u42 42) u90 90) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2264 u42 42),(R (R Z5849 u117 117) u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3384,Z7010,Z3384,Z3384⟩⟩,⟨⟨Z775,Z4932,Z775,Z775⟩,⟨Z1642,(R Z5476 u107 107),Z1642,Z1642⟩,⟨Z2498,Z6268,Z2498,Z2498⟩,⟨Z3612,Z7147,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R Z7459 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R (R Z5212 u42 42) u106 106),Z1070,Z1070⟩,⟨(R u68 Z1863 68),(R (R (R Z5616 u42 42) u106 106) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2828 56),Z6580,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4432 u42 42) u106 106),Z7661,(R u65 Z421 65)⟩,⟨(R Z1229 u84 84),(R (R Z5309 u117 117) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2024,(R (R (R (R Z5757 u42 42) u106 106) u107 107) u117 117),Z2024,Z2024⟩,⟨Z3115,Z6921,Z3115,Z3115⟩⟩,⟨⟨Z657,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7825 u52 52),Z657⟩,⟨Z1495,(R Z5401 u90 90),Z1495,Z1495⟩,⟨Z2336,Z6060,Z2336,Z2336⟩,⟨Z3437,Z7040,Z3437,Z3437⟩⟩,⟨⟨Z808,Z4958,Z808,Z808⟩,⟨(R u1 Z1666 1),(R Z5508 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6340,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7211,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R Z7256 u28 28),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4992 u42 42) u106 106),Z864,Z864⟩,⟨Z1750,Z5537,Z1750,Z1750⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z302 7),Z4097,(R Z7524 u28 28),(R u7 Z302 7)⟩,⟨Z1110,Z5240,Z1110,Z1110⟩,⟨Z1925,Z5658,Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z500,(R (R Z4557 u42 42) u106 106),(R Z7733 u28 28),Z500⟩,⟨Z1341,(R Z5340 u90 90),Z1341,Z1341⟩,⟨(R Z2081 u120 120),(R (R (R Z5782 u42 42) u106 106) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6957 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R (R (R Z4861 u42 42) u76 76) u106 106),Z705,Z705⟩,⟨Z1571,(R (R Z5433 u42 42) u106 106),Z1571,Z1571⟩,⟨Z2423,Z6154,Z2423,Z2423⟩,⟨Z3512,Z7088,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,Z7312,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 Z921 20),Z5030,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1797,Z5564,Z1797,Z1797⟩,⟨Z2658,Z6478,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),(R Z4252 u127 127),(R Z7578 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5268 u42 42) u106 106) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1966,(R (R Z5704 u117 117) u127 127),Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z559,(R (R Z4619 u107 107) u127 127),(R Z7754 u28 28),Z559⟩,⟨Z1384,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1384,Z1384⟩,⟨Z2242,(R Z5819 u117 117),Z2242,Z2242⟩,⟨Z3328,Z6988,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4890 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R Z5463 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2459,Z6224,Z2459,Z2459⟩,⟨Z3570,(R Z7130 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3832,Z7435,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z5195 u90 90),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨Z2735,(R Z6542 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4383 u42 42) u106 106),Z7614,(R u71 (R u68 Z365 68) 71)⟩,⟨Z1184,Z5286,Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6900,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z637,(R (R (R Z4774 u42 42) u76 76) u106 106),Z7777,Z637⟩,⟨Z1447,(R (R Z5384 u90 90) u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5859 u117 117) u127 127),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3390,(R Z7020 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z782,(R Z4940 u90 90),Z782,Z782⟩,⟨Z1649,Z5481,Z1649,Z1649⟩,⟨(R Z2502 u110 110),Z6284,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3616,(R Z7165 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z269,Z3881,(R Z7488 u52 52),Z269⟩,⟨(R Z1075 u117 117),Z5216,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1879,Z5625,Z1879,Z1879⟩,⟨Z2838,(R Z6594 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),Z4447,(R Z7688 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5315 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2042 56),(R (R Z5762 u42 42) u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3120,Z6925,Z3120,Z3120⟩⟩,⟨⟨(R u46 Z665 46),(R Z4808 u76 76),(R Z7835 u52 52),(R u46 Z665 46)⟩,⟨Z1499,(R (R Z5407 u90 90) u127 127),Z1499,Z1499⟩,⟨(R Z2345 u110 110),Z6076,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3446,(R Z7051 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z814 1),Z4968,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5512 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6352,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3663,Z7218,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z7240,(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z4977,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),(R Z5517 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2593,Z6374,Z2593,Z2593⟩⟩,⟨⟨Z288,Z3898,Z7508,Z288⟩,⟨Z1088,Z5224,Z1088,Z1088⟩,⟨Z1897,(R Z5631 u127 127),Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6622 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z452,(R (R Z4473 u42 42) u106 106),(R (R Z7695 u28 28) u52 52),Z452⟩,⟨(R u57 Z1248 57),(R Z5321 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2057,(R (R Z5768 u42 42) u106 106),Z2057,Z2057⟩,⟨(R u126 Z3195 126),Z6931,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z680,(R (R Z4822 u76 76) u117 117),(R Z7848 u52 52),Z680⟩,⟨(R u126 Z1542 126),(R (R Z5421 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6112,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3470,Z7069,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R Z7263 u52 52),(R u65 Z31 65)⟩,⟨(R u20 Z879 20),(R Z5011 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1760 u106 106),(R (R Z5544 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2643,Z6436,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z309 7),Z4197,(R Z7530 u28 28),(R u7 Z309 7)⟩,⟨Z1125,(R Z5246 u127 127),Z1125,Z1125⟩,⟨(R u46 Z1933 46),(R (R Z5665 u42 42) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2952 121),Z6688,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z518,(R (R Z4569 u42 42) u106 106),(R Z7740 u28 28),Z518⟩,⟨Z1368,(R Z5347 u90 90),Z1368,Z1368⟩,⟨(R u121 Z2128 121),(R Z5790 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z6972 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4867 u42 42) u76 76) u106 106) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1581,Z5438,Z1581,Z1581⟩,⟨Z2431,Z6168,Z2431,Z2431⟩,⟨Z3525,Z7099,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R Z7343 u28 28),(R u65 Z67 65)⟩,⟨Z956,Z5037,Z956,Z956⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5573 u117 117),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2664,(R Z6496 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z334,(R Z4265 u90 90),(R Z7592 u28 28),Z334⟩,⟨(R u71 Z1161 71),(R (R (R Z5273 u42 42) u106 106) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u110 110),(R (R Z5711 u42 42) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3019 57),Z6889,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z615,(R Z4691 u127 127),(R (R Z7761 u28 28) u52 52),Z615⟩,⟨Z1390,(R (R Z5372 u90 90) u127 127),Z1390,Z1390⟩,⟨Z2251,(R Z5828 u117 117),Z2251,Z2251⟩,⟨Z3372,(R Z6996 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z754,Z4923,Z754,Z754⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5468 u42 42) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u46 Z2469 46),Z6240,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3593,(R Z7136 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R Z7442 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R Z5200 u90 90),Z1038,Z1038⟩,⟨Z1855,(R (R (R Z5608 u42 42) u106 106) u107 107),Z1855,Z1855⟩,⟨(R u126 Z2815 126),(R Z6554 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4397,Z7638,(R u71 Z370 71)⟩,⟨(R u56 Z1197 56),(R Z5297 u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2013 71),(R Z5748 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6910,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4783 u76 76) u127 127),Z7791,Z649⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5391 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),Z6032,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3422,(R Z7025 u52 52),Z3422,Z3422⟩⟩,⟨⟨Z798,(R Z4950 u90 90),Z798,Z798⟩,⟨Z1654,(R Z5493 u127 127),Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z6304,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7175,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7246 u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4982 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R (R Z5522 u42 42) u106 106),Z1724,Z1724⟩,⟨Z2605,Z6386,Z2605,Z2605⟩⟩,⟨⟨Z292,(R (R Z4033 u76 76) u117 117),Z7515,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),Z5233,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1908,(R Z5637 u127 127),Z1908,Z1908⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6644,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4524,(R Z7710 u52 52),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),(R Z5328 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R (R (R Z5773 u42 42) u106 106) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3201 126),Z6942,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z689,(R (R Z4837 u76 76) u127 127),Z689,Z689⟩,⟨Z1557,Z5425,Z1557,Z1557⟩,⟨Z2401,Z6124,Z2401,Z2401⟩,⟨Z3500,(R Z7080 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7290 u52 52),Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5015 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,(R (R (R Z5550 u42 42) u106 106) u127 127),Z1765,Z1765⟩,⟨Z2647,Z6452,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),Z4221,Z7535,(R u7 Z317 7)⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨(R u46 Z1942 46),(R (R Z5670 u42 42) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2956 121),Z6698,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4583 u42 42) u106 106),(R Z7744 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1373,(R (R (R Z5353 u42 42) u90 90) u106 106),Z1373,Z1373⟩,⟨Z2198,(R Z5802 u107 107),Z2198,Z2198⟩,⟨Z3319,Z6977,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R Z4877 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,Z5443,Z1590,Z1590⟩,⟨(R Z2451 u127 127),Z6184,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,Z7382,(R u65 Z71 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5047 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1823,(R Z5582 u117 117),Z1823,Z1823⟩,⟨Z2700,Z6516,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4312 u90 90) u127 127),(R Z7596 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z5278 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R (R (R Z5716 u42 42) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z6893,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z625,(R Z4745 u76 76),(R Z7765 u28 28),Z625⟩,⟨Z1427,(R (R (R Z5376 u42 42) u90 90) u106 106),Z1427,Z1427⟩,⟨Z2261,(R Z5837 u127 127),Z2261,Z2261⟩,⟨Z3378,Z7003,Z3378,Z3378⟩⟩,⟨⟨Z771,(R Z4928 u107 107),Z771,Z771⟩,⟨Z1638,(R Z5473 u107 107),Z1638,Z1638⟩,⟨Z2488,(R Z6256 u28 28),Z2488,Z2488⟩,⟨Z3609,Z7141,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R Z7448 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5206 u90 90),Z1051,Z1051⟩,⟨(R u68 Z1860 68),(R (R Z5612 u42 42) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2825,(R Z6568 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4427,(R Z7648 u28 28),(R u1 Z398 1)⟩,⟨(R u56 Z1202 56),(R Z5303 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2021 71),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3104,Z6918,Z3104,Z3104⟩⟩,⟨⟨Z653,(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7810 u52 52),Z653⟩,⟨Z1485,(R (R Z5396 u90 90) u127 127),Z1485,Z1485⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3428,Z7033,Z3428,Z3428⟩⟩,⟨⟨(R Z805 u76 76),Z4955,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1658,(R Z5502 u127 127),Z1658,Z1658⟩,⟨(R u121 Z2535 121),Z6324,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7200 u52 52),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7252 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4987 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R (R Z5532 u42 42) u106 106),Z1739,Z1739⟩,⟨Z2611,Z6404,Z2611,Z2611⟩⟩,⟨⟨Z296,Z4071,Z7521,Z296⟩,⟨Z1107,(R (R Z5237 u42 42) u106 106),Z1107,Z1107⟩,⟨(R Z1922 u117 117),(R (R Z5649 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z6656,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4551 u127 127),(R Z7728 u52 52),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5336 u90 90) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2078,(R (R (R Z5778 u42 42) u106 106) u127 127),Z2078,Z2078⟩,⟨(R u126 Z3208 126),Z6950,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4853 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1563,(R Z5430 u127 127),Z1563,Z1563⟩,⟨Z2413,Z6136,Z2413,Z2413⟩,⟨Z3508,(R Z7085 u28 28),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,Z7300,(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5020 u42 42) u106 106) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1790,Z5560,Z1790,Z1790⟩,⟨Z2655,Z6468,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4240 u117 117),(R Z7559 u52 52),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5258 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5698 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6708,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z547,(R Z4595 u107 107),(R Z7751 u28 28),Z547⟩,⟨Z1377,(R Z5358 u90 90),Z1377,Z1377⟩,⟨Z2210,(R (R Z5812 u107 107) u117 117),Z2210,Z2210⟩,⟨Z3323,(R Z6982 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z739 71),(R Z4883 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u127 127),Z5456,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2455 46),Z6208,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3566,(R Z7126 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3828,(R Z7413 u28 28),(R u68 Z180 68)⟩,⟨(R u20 Z971 20),(R Z5056 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1847,(R (R Z5588 u42 42) u106 106),Z1847,Z1847⟩,⟨(R Z2716 u84 84),Z6532,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4356 u117 117),Z7601,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5283 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z5726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z631,(R Z4771 u76 76),Z7771,Z631⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R (R Z5381 u42 42) u90 90) u106 106) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2268 u42 42),(R Z5852 u127 127),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3385,Z7016,Z3385,Z3385⟩⟩,⟨⟨Z777,(R Z4933 u117 117),Z777,Z777⟩,⟨Z1643,(R (R Z5477 u107 107) u117 117),Z1643,Z1643⟩,⟨Z2499,Z6272,Z2499,Z2499⟩,⟨Z3613,(R Z7150 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3868,(R Z7472 u52 52),Z247⟩,⟨(R Z1072 u117 117),(R Z5213 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u68 Z1864 68),(R Z5617 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 Z2830 56),Z6584,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4435 u107 107),(R Z7671 u52 52),(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5312 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2030,(R (R (R Z5759 u42 42) u106 106) u107 107),Z2030,Z2030⟩,⟨Z3117,(R Z6922 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7828 u52 52),(R u46 Z659 46)⟩,⟨Z1496,(R (R Z5402 u90 90) u127 127),Z1496,Z1496⟩,⟨Z2339,(R Z6062 u28 28),Z2339,Z2339⟩,⟨Z3441,Z7042,Z3441,Z3441⟩⟩,⟨⟨(R Z809 u76 76),Z4961,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),Z5509,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6342 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7213 u52 52),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7257,(R u65 Z23 65)⟩,⟨(R u20 Z866 20),Z4995,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1751,(R Z5538 u117 117),Z1751,Z1751⟩,⟨(R Z2634 u52 52),Z6416,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4105 u117 117),(R Z7526 u28 28),(R u7 Z304 7)⟩,⟨Z1112,Z5241,Z1112,Z1112⟩,⟨(R u46 Z1926 46),(R Z5659 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6674,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z503,(R (R Z4559 u42 42) u106 106),(R Z7734 u28 28),Z503⟩,⟨Z1358,(R (R (R Z5342 u42 42) u90 90) u106 106),Z1358,Z1358⟩,⟨(R Z2082 u120 120),(R (R (R Z5784 u42 42) u106 106) u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4862 u42 42) u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,(R Z5434 u107 107),Z1572,Z1572⟩,⟨Z2425,Z6160,Z2425,Z2425⟩,⟨Z3515,Z7090,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R Z7322 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u20 Z924 20),Z5031,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5565 u127 127),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2660,Z6480,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),(R Z4259 u90 90),(R Z7588 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5269 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,(R Z5707 u127 127),Z1969,Z1969⟩,⟨(R u121 Z2964 121),Z6885,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4635 u117 117),(R (R Z7757 u28 28) u52 52),(R (R Z570 u4 4) u28 28)⟩,⟨Z1386,(R (R Z5364 u90 90) u107 107),Z1386,Z1386⟩,⟨Z2247,(R Z5822 u127 127),Z2247,Z2247⟩,⟨Z3333,(R Z6990 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4893 u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R (R (R Z5464 u42 42) u106 106) u107 107),Z1606,Z1606⟩,⟨Z2461,(R Z6226 u52 52),Z2461,Z2461⟩,⟨Z3572,(R Z7132 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3833,Z7436,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z5196 u90 90),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R u68 Z1851 68),(R (R Z5598 u42 42) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6544 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4384 u42 42) u106 106),Z7623,(R u71 (R u68 Z366 68) 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5288 u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6904,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z641,(R (R Z4775 u76 76) u107 107),Z7778,Z641⟩,⟨Z1458,(R (R Z5385 u90 90) u107 107),Z1458,Z1458⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5864 u117 117),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3412,Z7021,Z3412,Z3412⟩⟩,⟨⟨Z783,(R (R (R Z4942 u42 42) u90 90) u106 106),Z783,Z783⟩,⟨Z1650,Z5482,Z1650,Z1650⟩,⟨(R Z2503 u110 110),(R Z6288 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3617,(R Z7168 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z270,Z3882,(R Z7491 u28 28),Z270⟩,⟨Z1076,(R Z5218 u117 117),Z1076,Z1076⟩,⟨Z1885,Z5626,Z1885,Z1885⟩,⟨Z2839,(R Z6596 u52 52),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),(R Z4455 u117 117),(R Z7689 u28 28),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5317 u42 42) u90 90) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u56 Z2044 56),(R (R Z5763 u42 42) u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3121,Z6926,Z3121,Z3121⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4809 u76 76) u117 117),(R Z7838 u52 52),(R u46 Z667 46)⟩,⟨(R u126 Z1530 126),(R (R Z5411 u90 90) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2346 u110 110),Z6080,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3447,(R Z7058 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4969 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5513,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6356,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z7226,Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39155 ok39155)
