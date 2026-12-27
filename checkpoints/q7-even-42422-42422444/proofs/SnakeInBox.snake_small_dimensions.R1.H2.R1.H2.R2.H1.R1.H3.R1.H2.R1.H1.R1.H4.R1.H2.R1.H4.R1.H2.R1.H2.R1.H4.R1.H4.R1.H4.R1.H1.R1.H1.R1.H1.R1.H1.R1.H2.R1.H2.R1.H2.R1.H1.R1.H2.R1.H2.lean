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
private def s37402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955994812427) (lf 7969786154746709934100) (lf 57349)) (node (lf 1368103) (lf 119858311430188) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 981886985562439734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 1130493675819008012) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 900819985864507399) (lf 855785095008075808) (lf 95118293049477)) (node (lf 7449468971) (lf 126457528680550) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 864793391492759610) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 1130534359092019232) (lf 2056379) (lf 2056379))) (node (node (lf 10470203538) (lf 125351439925259) (lf 7969903260431649685546) (lf 10470203538)) (node (lf 100617327796375) (lf 837764097147093036) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930377) (lf 1026940574693621824) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 134705745215550) (lf 3260711) (lf 3260711))) (node (node (lf 10805829787) (lf 102260353220632) (lf 1071984269159415896) (lf 10805829787)) (node (lf 105015911309471) (lf 900822184887795764) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041039229092) (lf 15034056830) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408215) (lf 7010510422517748121612) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597579) (lf 13691486219) (lf 1044943975133790228) (lf 1597579)) (node (lf 19864616998) (lf 126454307012660) (lf 19864616998) (lf 19864616998)) (node (lf 1477229061658452036) (lf 864791192469504054) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2007251) (lf 1103478675661520916) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 102263037575179) (lf 7305703376888051138596) (lf 1187979)) (node (lf 35737416622125) (lf 125359359230052) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 112162669314106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018081) (lf 138001058676774) (lf 17249018081) (lf 17249018081))) (node (node (lf 12215050386) (lf 109961632350232) (lf 1044953872617635888) (lf 12215050386)) (node (lf 1531963) (lf 8486403088396713525292) (lf 1531963) (lf 1531963)) (node (lf 1576312102153994270) (lf 1116998268758081600) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3375413) (lf 138004280246352) (lf 3375413) (lf 3375413))) (node (node (lf 106113677910173) (lf 105561572507672) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1116998268757737524) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 136354475212886) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 882806691430170636) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 864785695783780396) (lf 828759098526138390) (lf 11074117765)) (node (lf 1417261) (lf 864793393506025530) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 119858981945398) (lf 15638077641) (lf 15638077641)) (node (lf 8523817079) (lf 1130512368188047382) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 1117002668079775816) (lf 1044939578160955428) (lf 5436088337)) (node (lf 105564995944592) (lf 837764092583641132) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 9150611983537613340730) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 1103500667370799146) (lf 3383707) (lf 3383707))) (node (node (lf 102814874558611) (lf 119858310512664) (lf 127556906319946) (lf 102814874558611)) (node (lf 9224227824150619963546) (lf 123159933452332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345441441) (lf 109959619199048) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309887) (lf 6493920523659648335884) (lf 3309887) (lf 3309887))) (node (node (lf 2886000675) (lf 14630436888) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 136353133035572) (lf 5033730115) (lf 5033730115)) (node (lf 136904835899593) (lf 125358956331108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424627) (lf 7969903243938975268876) (lf 3424627) (lf 3424627)))) (node (node (node (lf 106507) (lf 105557411659787) (lf 1044943975268007958) (lf 106507)) (node (lf 103915460059277) (lf 1035933477881299008) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323595) (lf 1026920779055136822) (lf 130306155323595) (lf 130306155323595)) (node (lf 25233924214) (lf 1130517866014703642) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 126450683002891) (lf 7305766428382346068006) (lf 10403094675)) (node (lf 169328347742228) (lf 819749695953223724) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 112163071639616) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 134703329247300) (lf 3277079) (lf 3277079))) (node (node (lf 720662262378037388) (lf 7113965592) (lf 1044957172092092478) (lf 720662262378037388)) (node (lf 69823350956087) (lf 1035922480751755308) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 109959619362888) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 1044917586317459468) (lf 3342663) (lf 3342663))) (node (node (lf 6778298403) (lf 125351439925272) (lf 6778298403) (lf 6778298403)) (node (lf 11953940559313576148996) (lf 15033253940) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307430383788) (lf 136354475262072) (lf 130307430383788) (lf 130307430383788)) (node (lf 3383707) (lf 6272631656766815633428) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 7113736199) (lf 891813891221798932) (lf 286731)) (node (lf 88859811120685952352403462) (lf 94568469839916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 837769593363054646) (lf 127007486189767) (lf 127007486189767)) (node (lf 24696963120) (lf 1103478675124649996) (lf 24696963120) (lf 24696963120))) (node (node (lf 6346382602072256233604) (lf 864793387331960843) (lf 127555698163744) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 14631010390) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 1008916280176607290) (lf 7449731143) (lf 7449731143)) (node (lf 2105589) (lf 1103478676735262756) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 891813893100847152) (lf 1237015)) (node (lf 9076653869361651925158) (lf 981890283426283564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644776136) (lf 119859653361728) (lf 16644776136) (lf 16644776136)) (node (lf 3424553) (lf 1130534361507938372) (lf 3424553) (lf 3424553))) (node (node (lf 10671579287) (lf 102261695397912) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 1026922976333217844) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 1117019165116268646) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 7231889365801174908940) (lf 3277151) (lf 3277151)))) (node (node (node (lf 873787397950750852) (lf 10469851147) (lf 1071984264596013076) (lf 873787397950750852)) (node (lf 58827831894059) (lf 837769596718497846) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512069) (lf 1008916279908171830) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 1103496267847827476) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 119859652853767) (lf 855785095276511268) (lf 1302667)) (node (lf 401453) (lf 15033663614) (lf 401453) (lf 401453)) (node (lf 1513254010252492816) (lf 102263037804602) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3162371) (lf 1130517866820010022) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346069) (lf 15033663512) (lf 891817192172601406) (lf 48929945346069)) (node (lf 1414164371814629418) (lf 119860459044908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195679) (lf 123158994157640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 1103512765085892696) (lf 3506485) (lf 3506485))) (node (node (lf 123705863938193) (lf 123158724673560) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 119860189790260) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 126450951569494) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457387) (lf 1071957875780075532) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 119858311290924) (lf 882806692101259286) (lf 13221798021)) (node (lf 26941055082509) (lf 119859250954298) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486230763019452426) (lf 100064014549046) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8523800679) (lf 134705744887830) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 14631403531) (lf 1044953871812329508) (lf 11879456909)) (node (lf 3557187619) (lf 94563771777068) (lf 3557187619) (lf 3557187619)) (node (lf 119860928987282) (lf 1035930177333149754) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260685) (lf 138001058758704) (lf 3260685) (lf 3260685))) (node (node (lf 120407194820755) (lf 94565113888792) (lf 127557845844056) (lf 120407194820755)) (node (lf 12685107373) (lf 119858311184428) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214564909216) (lf 1117012567778066504) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408193) (lf 7305577262904345001996) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 7114244120) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 125351037157428) (lf 13624713411) (lf 13624713411)) (node (lf 136355080093896) (lf 136354072559722) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 1044949472155140108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155211) (lf 14630871092) (lf 6125039693076896153626) (lf 1155211)) (node (lf 8707709976289488486564) (lf 112163609083976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1116992771199942710) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956299961) (lf 1130534358689366042) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013723795) (lf 125358956118027) (lf 7969876236634862157862) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 819749697295401004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 1035940077366984768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162395) (lf 134704134553680) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413179532) (lf 864791188308672536) (lf 8781560015069509140550) (lf 846764701413179532)) (node (lf 69823216705583) (lf 837769590141796404) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 136353133035606) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 6272586616372495335436) (lf 3293515) (lf 3293515))) (node (node (lf 3557072901) (lf 1117019159478976536) (lf 3557072901) (lf 3557072901)) (node (lf 125907840344261) (lf 125351439925300) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960527) (lf 1117018059967381604) (lf 7449960527) (lf 7449960527)) (node (lf 3506559) (lf 7231862348601457147924) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 94568469331979) (lf 1071957876316946452) (lf 548899)) (node (lf 100067236438178) (lf 102265050841140) (lf 100067236438178) (lf 100067236438178)) (node (lf 126457663258823) (lf 918839889314185270) (lf 126457663258823) (lf 126457663258823)) (node (lf 974899) (lf 1130507969470382092) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 123157785034759) (lf 1044953871543894048) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 136349911810134) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 9150485882748046737466) (lf 14966989007) (lf 14966989007)) (node (lf 2007229) (lf 1130514568150859812) (lf 2007229) (lf 2007229))) (node (node (lf 84022336846697872777953286) (lf 136348770959466) (lf 1071957878195994672) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 864785693569187884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 123158188245056) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 138004280164422) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 112163071459352) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 900825483422728244) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012120989734) (lf 136353133084792) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391845) (lf 7969759128750899150860) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 10470014983) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 102816082665643) (lf 100066027814966) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 900819989488533558) (lf 14564270279) (lf 14564270279)) (node (lf 2056371) (lf 1103512760522489876) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 105560230330379) (lf 972878685588357156) (lf 1695903)) (node (lf 4362477585) (lf 125354795581540) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 119859250544698) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 1130534359494672422) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 136349911810072) (lf 1071961177267748926) (lf 1269787)) (node (lf 105016045559979) (lf 1117004869317623852) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269275294) (lf 1117004871196672072) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 134706148212846) (lf 3424567) (lf 3424567))) (node (node (lf 1008894837821505680) (lf 1117002666804314136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197630113) (lf 109958276907060) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 8456585302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375473) (lf 1044939576550342668) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13490069637) (lf 94567328989228) (lf 127555698081814) (lf 13490069637)) (node (lf 1351104630041640972) (lf 1116994972639232058) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410282221763) (lf 119858982109238) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 1130493676758532122) (lf 7986798647) (lf 7986798647))) (node (node (lf 1712273) (lf 125358016593931) (lf 882806693175001126) (lf 1712273)) (node (lf 12282388643) (lf 1035922479140732972) (lf 12282388643) (lf 12282388643)) (node (lf 729109) (lf 918844288031850560) (lf 729109) (lf 729109)) (node (lf 3211535) (lf 1130514568956166192) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539944263818) (lf 105557411659800) (lf 7969876249829001691198) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 1117015864433901612) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 1117015866312949832) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 125358956118040) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 8456421428) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 125359358820452) (lf 58830516477995) (lf 58830516477995)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155085) (lf 7113965579) (lf 7453250302382673575962) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1026930676673052744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 918839889582620730) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303956185273) (lf 1130500274231050272) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 14630764555) (lf 1071984265803972646) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 7379535393577343860780) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 119859653034048) (lf 5973401625) (lf 5973401625)) (node (lf 3326235) (lf 138003608961118) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 123157516566552) (lf 1071984267951456326) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 100061329932340) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 126458468597862) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244369) (lf 1044923083875680268) (lf 3244369) (lf 3244369))) (node (node (lf 125905692565667) (lf 136347898544152) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649893058) (lf 1117019159478976564) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927727) (lf 126452293779558) (lf 7449927727) (lf 7449927727)) (node (lf 94560952975371) (lf 828753600833699860) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 1335429) (lf 102265051504698) (lf 7969849205141493235732) (lf 1335429)) (node (lf 1035927981531652258) (lf 10469687348) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933166964805) (lf 8412580088802280210486) (lf 48933166964805) (lf 48933166964805)) (node (lf 1666396739890462770) (lf 1130488178797658132) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385035) (lf 102261695397899) (lf 7969759141945038684196) (lf 385035)) (node (lf 16040452263) (lf 126458468204646) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1026932877709574202) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563640414) (lf 1130534359360454692) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517546408279781031942) (lf 10469408792) (lf 1044942877501194288) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 900814489246040108) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126020317460381850) (lf 1026926276613275712) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391789) (lf 1130534361910591562) (lf 3391789) (lf 3391789))) (node (node (lf 1297054836638023696) (lf 1026926274868150296) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 175926222913568) (lf 123158187737140) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 136354072559702) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539301) (lf 7453277316283856453644) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1220741) (lf 819749693805658119) (lf 828753600967917590) (lf 1220741)) (node (lf 783720904639398026) (lf 1035927980323160118) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 128107668906181) (lf 1026932877441138742) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224480056518695862450) (lf 1130494776001740822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731789) (lf 112163608395787) (lf 7231979450987862016036) (lf 2214731789)) (node (lf 105564995961004) (lf 136349911810154) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229322191048) (lf 123157785428026) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3350935) (lf 1130507971483648042) (lf 3350935) (lf 3350935))) (node (node (lf 10404224882845061103626) (lf 864785690750451736) (lf 972886383511928902) (lf 10404224882845061103626)) (node (lf 105015911211163) (lf 1035922479141011500) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490641) (lf 1026930672914841672) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 5903624713299868942348) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 125358016593944) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 14631403572) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 15034171518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 7969885229540465754124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1638532) (lf 94567329153068) (lf 7674701301061115166742) (lf 1638532)) (node (lf 130304007577771) (lf 105563585953856) (lf 130304007577771) (lf 130304007577771)) (node (lf 981897982156300426) (lf 123157516992566) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16577781943) (lf 138001058578458) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 136353133191288) (lf 972878685722574886) (lf 1204243)) (node (lf 837769598262853778) (lf 6863008545114027376684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775721031) (lf 8486403099391829803072) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 1130525564072607792) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 14630158360) (lf 7969930293024530235454) (lf 88521223397517)) (node (lf 35738356244511) (lf 9150611975841031946284) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181459523) (lf 1026930674659786824) (lf 7181459523) (lf 7181459523)) (node (lf 3211591) (lf 6272568601973985820684) (lf 3211591) (lf 3211591))) (node (node (lf 15235113123) (lf 14630764568) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 14630600756) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 1117019166458445926) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 7969669061156398088212) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1206988890464952330) (lf 8456142859) (lf 6493992592248802672672) (lf 1206988890464952330)) (node (lf 4228259887) (lf 109961632792648) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 8412580091001303466042) (lf 5436465227) (lf 5436465227)) (node (lf 9445854497302812229816) (lf 1130517866417356832) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3556974613) (lf 15033524330) (lf 855785095679164458) (lf 3556974613)) (node (lf 101717107859607) (lf 1008908582655574060) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 105560230510656) (lf 8120901705) (lf 8120901705)) (node (lf 3277089) (lf 1130512370872401982) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 100064014286872) (lf 1044953874765119568) (lf 6375596059)) (node (lf 106115691405471) (lf 100062672109620) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132901) (lf 125359359623268) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473749) (lf 7453223273088327909388) (lf 3473749) (lf 3473749))) (node (node (lf 1026915284114751620) (lf 864785696924631084) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878649892996) (lf 136347898544180) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 110621361574202983892762670) (lf 1130484879725854732) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 102263909990424) (lf 7969741118750436147220) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 155653) (lf 109960491499544) (lf 1044931880505704468) (lf 155653)) (node (lf 6912532515) (lf 123156846313516) (lf 6912532515) (lf 6912532515)) (node (lf 98531217821735768226848774) (lf 1008908583326662710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407076245678) (lf 1130494775330652172) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 900819985864507403) (lf 882806692772347936) (lf 112710479093893)) (node (lf 4228243495) (lf 13691486314) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 918844287629197370) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 1130494776941264932) (lf 2105595) (lf 2105595))) (node (node (lf 10000416900) (lf 1117018059967332363) (lf 1044949474168406058) (lf 10000416900)) (node (lf 105015642742935) (lf 7379562415175108132908) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007624) (lf 1035947773948379200) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309863) (lf 138004280098878) (lf 3309863) (lf 3309863))) (node (node (lf 10805829783) (lf 119859250151448) (lf 10805829783) (lf 10805829783)) (node (lf 7084410014100092207262) (lf 112162668757044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9003056068993060733092) (lf 125358016643172) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424599) (lf 7453232280287582666764) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335443) (lf 10470121558) (lf 1044949472692011028) (lf 1335443)) (node (lf 19864616996) (lf 10469851188) (lf 19864616996) (lf 19864616996)) (node (lf 114912455614661) (lf 918844287360761910) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 1130500273425743892) (lf 2007219) (lf 2007219))) (node (node (lf 1302673) (lf 900825487919087680) (lf 7674638258362913259556) (lf 1302673)) (node (lf 401455) (lf 126458870857830) (lf 401455) (lf 401455)) (node (lf 1712209) (lf 119859250380858) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 1130507971215212582) (lf 17249018049) (lf 17249018049))) (node (node (lf 12215107735) (lf 13691486232) (lf 8781623053369664536624) (lf 12215107735)) (node (lf 34638576115755) (lf 900814490588217388) (lf 34638576115755) (lf 34638576115755)) (node (lf 1576329145188204574) (lf 105561572851776) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3391797) (lf 1130534362313244752) (lf 3391797) (lf 3391797))) (node (node (lf 123705863954589) (lf 112163608395800) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744817) (lf 105561572507700) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 15033417814) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359083) (lf 936849886958714892) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 112161729118219) (lf 7010555464011580047382) (lf 13221601413)) (node (lf 26941055131685) (lf 900822190525055034) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638143177) (lf 123157516828726) (lf 15638143177) (lf 15638143177)) (node (lf 8121147495) (lf 1130514567211335702) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 109959619084295) (lf 1044942876695887908) (lf 5436219409)) (node (lf 1466419) (lf 864785690750517292) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 1026922978078392378) (lf 712787) (lf 712787)) (node (lf 3178765) (lf 1130522265135022122) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 123156845395992) (lf 972891881070067792) (lf 120407060603027)) (node (lf 9224218816401005428890) (lf 1026940573351444524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345375905) (lf 123159933681736) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326271) (lf 828743704692031500) (lf 3326271) (lf 3326271))) (node (node (lf 3422871587) (lf 15033090072) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 13691240500) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 126458467795046) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473779) (lf 8191264172823892541452) (lf 3473779) (lf 3473779)))) (node (node (node (lf 221195) (lf 105562444922932) (lf 1044946174291296278) (lf 221195)) (node (lf 130303739125901) (lf 105563586117696) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 1035927976967716918) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 1130522264061280282) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 7114244107) (lf 7674701309857208188966) (lf 12013707411)) (node (lf 1499191) (lf 981884785868062764) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 119860459208768) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293463) (lf 134703463465030) (lf 3293463) (lf 3293463))) (node (node (lf 846764701413228692) (lf 136347495333912) (lf 1044943978355015748) (lf 846764701413228692)) (node (lf 69823350956079) (lf 1116987273641803820) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504007363) (lf 1117002667207360584) (lf 15504007363) (lf 15504007363)) (node (lf 3424585) (lf 8781325796003048243212) (lf 3424585) (lf 3424585))) (node (node (lf 55528357404707) (lf 1117018059967332376) (lf 55528357404707) (lf 55528357404707)) (node (lf 112713432342723) (lf 136354475212852) (lf 112713432342723) (lf 112713432342723)) (node (lf 1957999) (lf 1035953265735155812) (lf 1957999) (lf 1957999)) (node (lf 3408255) (lf 6493992585651732906004) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 7113736203) (lf 936849887495585812) (lf 548875)) (node (lf 100617059360931) (lf 1116987276057837612) (lf 100617059360931) (lf 100617059360931)) (node (lf 113263121064130) (lf 9150422830154240180278) (lf 113263121064130) (lf 113263121064130)) (node (lf 202317522141232) (lf 1130500272888872972) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 7526974222789667537028) (lf 112162668756999) (lf 1044939577892519968) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 125354795368534) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8412616119798322495546) (lf 7449862223) (lf 7449862223)) (node (lf 2105581) (lf 1130500274499485732) (lf 2105581) (lf 2105581))) (node (node (lf 47830836387863) (lf 126452293746699) (lf 936849889374634032) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 1008911881190506540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007624) (lf 1026943873228505152) (lf 136354476007624) (lf 136354476007624)) (node (lf 3457321) (lf 1130514570432561222) (lf 3457321) (lf 3457321))) (node (node (lf 12819095707) (lf 1116994970222805016) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 102261695397940) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 126457528434790) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 10470121578) (lf 6125012669280108625942) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 864791194482769974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035271) (lf 8412616117599299239990) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023603) (lf 1103500665894404116) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1026926274868150279) (lf 882806693040783396) (lf 1433739)) (node (lf 4362477613) (lf 1035953269090599012) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 123159933567034) (lf 114912858317001) (lf 114912858317001)) (node (lf 3187075) (lf 1130522264866586662) (lf 3187075) (lf 3187075))) (node (node (lf 48930482233367) (lf 125354795368472) (lf 936853188446388286) (lf 48930482233367)) (node (lf 1414164371814629402) (lf 123158993928236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373646) (lf 1026932878649098312) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522869) (lf 1130534362850115672) (lf 3522869) (lf 3522869))) (node (node (lf 123708011454621) (lf 1026930672914726936) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 123158724673588) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1117019159478976598) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539307) (lf 7305766414088694906892) (lf 3539307) (lf 3539307)))) (node (node (node (lf 188423) (lf 1026915279751708683) (lf 891813891356016662) (lf 188423)) (node (lf 11068262641749675245580) (lf 123157785837626) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175328513094792527882) (lf 123159933534262) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800663) (lf 138004279771158) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 14631403659) (lf 828755801064947750) (lf 14026940557)) (node (lf 3557187603) (lf 119858310578220) (lf 3557187603) (lf 3557187603)) (node (lf 729171) (lf 1116994970223198266) (lf 729171) (lf 729171)) (node (lf 3293453) (lf 1130507971886301232) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 1116987273641295896) (lf 1071975470918910040) (lf 120409073868947)) (node (lf 12685107357) (lf 1026943871886327852) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564843680) (lf 119860190232648) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440961) (lf 7453151215494289850380) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 136347495612440) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 126450683002932) (lf 14161584323) (lf 14161584323)) (node (lf 136355080077512) (lf 14630764650) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375481) (lf 1044953870201716748) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1269899) (lf 15033524276) (lf 1044923084815204378) (lf 1269899)) (node (lf 8707655931444491223180) (lf 109961632464968) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 100064014712886) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905775456441) (lf 1130493677161185312) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 126458467762187) (lf 7969885243834116915238) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 9150404810258172526636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 112163071803456) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 138002669437008) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 900819985864507416) (lf 1044949476047454278) (lf 1302559)) (node (lf 69823216705567) (lf 864791188308672564) (lf 69823216705567) (lf 69823216705567)) (node (lf 195719848542276) (lf 13691240534) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342667) (lf 6493947545257412608012) (lf 3342667) (lf 3342667))) (node (node (lf 6778429477) (lf 126452293746712) (lf 6778429477) (lf 6778429477)) (node (lf 112713432342661) (lf 1117018059967332404) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960495) (lf 125352782151780) (lf 7449960495) (lf 7449960495)) (node (lf 3539327) (lf 7305649324896429572116) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469408779) (lf 7231979442191768993812) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 105563585773620) (lf 126455515504802) (lf 126455515504802)) (node (lf 126457663250626) (lf 864791189785149494) (lf 126457663250626) (lf 126457663250626)) (node (lf 811091) (lf 1130512367516958732) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 1026922976333217799) (lf 1071984265401319456) (lf 139275)) (node (lf 12819226795) (lf 10470015062) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 900822188511789114) (lf 16040730831) (lf 16040730831)) (node (lf 1941693) (lf 1130517866685792292) (lf 1941693) (lf 1941693))) (node (node (lf 84023517438318590189256710) (lf 8456585227) (lf 7969849220534656024624) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 9150449846254446313516) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967331868874) (lf 8486529200181396406336) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260715) (lf 1130534361642156102) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 105558888153112) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 112163071459380) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 15034171478) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424613) (lf 8191120057635816423436) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 10470014987) (lf 1044923084546768918) (lf 4630683653)) (node (lf 102815948431523) (lf 119858982518838) (lf 102815948431523) (lf 102815948431523)) (node (lf 15638012103) (lf 112162400550966) (lf 15638012103) (lf 15638012103)) (node (lf 1859795) (lf 1130534358286712852) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 1116998268757737483) (lf 999900283352629284) (lf 1695919)) (node (lf 106114751783085) (lf 126454307045478) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 1117012566838542394) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 1103478677137915946) (lf 3252619) (lf 3252619))) (node (node (lf 10404224882845061103626) (lf 10470015000) (lf 891820490707484740) (lf 10404224882845061103626)) (node (lf 105016045559963) (lf 112161729789996) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610177917086) (lf 112163608838216) (lf 122610177917086) (lf 122610177917086)) (node (lf 3359035) (lf 138004683096174) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079196) (lf 109959619084312) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 1117002666804314164) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8781695141208057757862) (lf 125359359737956) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408241) (lf 7305793435686459179020) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1179780) (lf 1116987273641295883) (lf 1071957876451164182) (lf 1179780)) (node (lf 1351106279510409228) (lf 102265051398202) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416439491) (lf 1117012566570106934) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986667575) (lf 1130494776270176282) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 126457528238091) (lf 891813892429758502) (lf 11879587985)) (node (lf 12282388627) (lf 94565113954348) (lf 12282388627) (lf 12282388627)) (node (lf 5973254165) (lf 900825484362317888) (lf 5973254165) (lf 5973254165)) (node (lf 3244303) (lf 1130517867491098672) (lf 3244303) (lf 3244303))) (node (node (lf 8043618171440365453450) (lf 109955995041816) (lf 1044942878440718398) (lf 8043618171440365453450)) (node (lf 1564735) (lf 123156846067756) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 123158725115976) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 1044916486805815308) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 126458467762200) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 15034171444) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 1117018066946818148) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3473785) (lf 6493929535256949604372) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9887652990688889487364) (lf 9329000500) (lf 7969759136447480545306) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1035937875927810120) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 864793388808405050) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136904835801273) (lf 138001058627616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 125359359090788) (lf 828759099868315690) (lf 1220629)) (node (lf 105015777091751) (lf 918836590108164140) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882121) (lf 123158187917376) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 16443572408) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 1035927976698888216) (lf 1044949476315889738) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 119858981683252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108474425509) (lf 14631403626) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260753) (lf 6493992581253686394892) (lf 3260753) (lf 3260753))) (node (node (lf 125905692565637) (lf 94568469397548) (lf 125905692565637) (lf 125905692565637)) (node (lf 918844288368394372) (lf 126452293746740) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735087) (lf 1117019159881777254) (lf 8523735087) (lf 8523735087)) (node (lf 9328558104) (lf 7010510426915794632724) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 1597573) (lf 105563585773579) (lf 1044939577087213588) (lf 1597573)) (node (lf 3288653861) (lf 14631010356) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 8486367065097252634678) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023669) (lf 1103472078591655956) (lf 2023669) (lf 2023669))) (node (node (lf 647179) (lf 102263910383674) (lf 1044928583044513828) (lf 647179)) (node (lf 16040583343) (lf 14631010410) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 1035940076964331578) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640382) (lf 1130496976098770982) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985488019) (lf 100066027552792) (lf 8781532981377116962864) (lf 100615985488019)) (node (lf 16644513974) (lf 981894681472860204) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 1035933474525855808) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 1103500669920936016) (lf 3440941) (lf 3440941))) (node (node (lf 1297071879269629968) (lf 1035933474257109016) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691421857) (lf 1026926274868150324) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777063) (lf 14630764630) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 7969786150348663422988) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1351813) (lf 819749693805658123) (lf 7010510428015306260502) (lf 1351813)) (node (lf 837765199746654346) (lf 100066027978806) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564270277) (lf 112162400714806) (lf 14564270277) (lf 14564270277)) (node (lf 2040053) (lf 1130496975025029142) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 112163608944712) (lf 7305766427282834440228) (lf 3288473613)) (node (lf 97318457409680) (lf 10470015082) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 1117015865373425722) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3449251) (lf 1130512369530224682) (lf 3449251) (lf 3449251))) (node (node (lf 87421711769747) (lf 900814488306286616) (lf 999907981276201030) (lf 87421711769747)) (node (lf 102816351084699) (lf 94565114232876) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 1035937872303800392) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 6051198665889813790732) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 13691076632) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 15034056756) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835916005) (lf 1035953273251348580) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539313) (lf 8191246158425383026700) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1638544) (lf 102258474123275) (lf 7969849206241004863510) (lf 1638544)) (node (lf 103915460059301) (lf 119859653607488) (lf 103915460059301) (lf 103915460059301)) (node (lf 981896882577490058) (lf 1117015865104990262) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136356019617974) (lf 1130507970409906202) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1543675923) (lf 13691240455) (lf 999900283486847014) (lf 1543675923)) (node (lf 169328347856932) (lf 7084369473998944649260) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232775720983) (lf 900825485704495168) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 134705745100848) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 15032811544) (lf 1044949475510583358) (lf 86322065875085)) (node (lf 69823350956091) (lf 1026915281496997932) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181459491) (lf 1035937872572366920) (lf 7181459491) (lf 7181459491)) (node (lf 3227975) (lf 7010438364923710062604) (lf 3227975) (lf 3227975))) (node (node (lf 8338730055520019054755) (lf 125359358771224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778560579) (lf 136354072559668) (lf 6778560579) (lf 6778560579)) (node (lf 15906676941) (lf 126458870612070) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 1044917586854330388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293082253) (lf 9329164340) (lf 828753601639006240) (lf 95118293082253)) (node (lf 7449485359) (lf 14631403676) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 8486367067296275890234) (lf 5436465223) (lf 5436465223)) (node (lf 9187586568371679461560) (lf 1130525562998865952) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10182836929063844724740) (lf 136354475368568) (lf 127555698245674) (lf 10182836929063844724740)) (node (lf 135802102669479) (lf 8412553061706957799468) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 1116998268757917760) (lf 5973286937) (lf 5973286937)) (node (lf 3326241) (lf 1130514569895690302) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 864793387331960856) (lf 8781623070961850581072) (lf 4228112407)) (node (lf 106115691372719) (lf 1116992771199516724) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108474179749) (lf 126458871251046) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490133) (lf 7969732107153134878732) (lf 3490133) (lf 3490133))) (node (node (lf 125355399856260) (lf 900814493943660588) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 7379535399074901999670) (lf 1630279) (lf 1630279)) (node (lf 16040902862) (lf 1130485979237498892) (lf 16040902862) (lf 16040902862)) (node (lf 105557411430407) (lf 6494019607249497178132) (lf 105557411430407) (lf 105557411430407)))))) (node (node (node (node (node (lf 548869) (lf 13690404875) (lf 855785094202769428) (lf 548869)) (node (lf 6912598055) (lf 1026915283510263852) (lf 6912598055) (lf 6912598055)) (node (lf 98531217821735768159698950) (lf 8412553067204515938358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449747505) (lf 1103475376589717516) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552835717) (lf 119858982379574) (lf 891813892027105312) (lf 112711552835717)) (node (lf 7449468967) (lf 136353133330552) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 900822185827434554) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 1103475378200330276) (lf 2056429) (lf 2056429))) (node (node (lf 85771907383428) (lf 125352782102539) (lf 855785096081817648) (lf 85771907383428)) (node (lf 135801968320663) (lf 918839888643096620) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034163400) (lf 119859653197888) (lf 15034163400) (lf 15034163400)) (node (lf 3375401) (lf 1103512763341062206) (lf 3375401) (lf 3375401))) (node (node (lf 12819112095) (lf 1026922976333217816) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299327662) (lf 119859250151476) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9003074083391570215076) (lf 1117018065604640868) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 8191102043237306908684) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597587) (lf 125354795368459) (lf 1044953870738587668) (lf 1597587)) (node (lf 1400875) (lf 136349911810100) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 900819986804178998) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056439) (lf 134702523645972) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 112163071459339) (lf 7969786163542802956324) (lf 1433745)) (node (lf 4362477615) (lf 15033663594) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 123157785264186) (lf 5436465225) (lf 5436465225)) (node (lf 17248821441) (lf 1130512369261789222) (lf 17248821441) (lf 17248821441))) (node (node (lf 100066162565266) (lf 10469687320) (lf 1071984266475061296) (lf 100066162565266)) (node (lf 34638576050203) (lf 9150485875051465343020) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382309134366) (lf 1116998269160849472) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3424565) (lf 134705745428568) (lf 3424565) (lf 3424565))) (node (node (lf 123708011454623) (lf 109956934729752) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 112163608395828) (lf 141300197744801) (lf 141300197744801)) (node (lf 127008828350631) (lf 1035953265466703958) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391851) (lf 972878683977744396) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 119858310512647) (lf 1044931880639922198) (lf 11074183301)) (node (lf 26941055131661) (lf 112162669559866) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769540) (lf 1026920777310191670) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8121147479) (lf 1130517865746268182) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 109959619084299) (lf 1044943976207532068) (lf 1187981)) (node (lf 3691421747) (lf 900814488306352172) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1035930175990972474) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 1130525563669954602) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 1026915279751708696) (lf 127557308973136) (lf 120409073885339)) (node (lf 9224227823600260169882) (lf 119858311020588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909264) (lf 1026940575230492744) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3350935) (lf 7010429357724455305228) (lf 3350935) (lf 3350935))) (node (node (lf 6644097059) (lf 125351037157400) (lf 6644097059) (lf 6644097059)) (node (lf 6644392003) (lf 14630436916) (lf 6644392003) (lf 6644392003)) (node (lf 128108541542600) (lf 1117019166055792742) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506547) (lf 1044946173620207628) (lf 3506547) (lf 3506547)))) (node (node (node (lf 352267) (lf 109955995041799) (lf 1044949472826228758) (lf 352267)) (node (lf 97318390243469) (lf 1116998271174115392) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9150620988537844842550) (lf 112713566560397) (lf 112713566560397)) (node (lf 25233924184) (lf 1130525562596212762) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161191059) (lf 8456421387) (lf 7969849215037097885734) (lf 14161191059)) (node (lf 34638307581975) (lf 1008906383632285740) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 123158994092096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326231) (lf 138001998348358) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413228684) (lf 8456142872) (lf 1044949475913236548) (lf 846764701413228684)) (node (lf 69823350956063) (lf 94566456573996) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 126457528238166) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 6051225687487578062860) (lf 3195211) (lf 3195211))) (node (node (lf 3557138469) (lf 125352782102552) (lf 3557138469) (lf 3557138469)) (node (lf 125907571876035) (lf 15033417780) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449960551) (lf 9150621013826612281444) (lf 7449960551) (lf 7449960551)) (node (lf 3441023) (lf 828752501322055700) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 9329000472) (lf 999900282278887444) (lf 286739)) (node (lf 127005875298467) (lf 94568470003756) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177416278210) (lf 837769594705231926) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 24696717360) (lf 134702523580428) (lf 24696717360) (lf 24696717360))) (node (node (lf 7527046280383705464964) (lf 112162668757003) (lf 1044943975939096608) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 126454307012694) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 8486403096093294919738) (lf 14027448523) (lf 14027448523)) (node (lf 2105533) (lf 1130507971080994852) (lf 2105533) (lf 2105533))) (node (node (lf 47832447000599) (lf 136347495776263) (lf 972878686393663536) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8412580083304722071596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 123158188081216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 1130517868967493702) (lf 3522857) (lf 3522857))) (node (node (lf 14966579355) (lf 102263037575192) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 1116994970222805044) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13208400242012121219142) (lf 136353133035626) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 7453250294686092181516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 136349911810055) (lf 6272586621870053474326) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 900819991501799478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 900819988146356278) (lf 14027399367) (lf 14027399367)) (node (lf 2056419) (lf 134705744871444) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 1026926274868150283) (lf 891813892295540772) (lf 1695883)) (node (lf 532529) (lf 125354795417700) (lf 532529) (lf 532529)) (node (lf 123709085573325) (lf 1026940574290968634) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 1130525563401519142) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233365) (lf 126454307012632) (lf 972881985465417790) (lf 48930482233365)) (node (lf 1414164371814563866) (lf 1026932876770050092) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373598) (lf 1035940077903855688) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359031) (lf 134705745477726) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454609) (lf 1035937872303685656) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695665) (lf 1026930672914726964) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805189808295) (lf 126452293746774) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 7453340366678639755276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 1035922479140667403) (lf 936849887629803542) (lf 319495)) (node (lf 1351106279510458404) (lf 1026922980091658298) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113813212455107) (lf 1026940574022533174) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 1130534358420930582) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319057) (lf 15034056843) (lf 828759099599880230) (lf 1319057)) (node (lf 3959873587) (lf 123156845461548) (lf 3959873587) (lf 3959873587)) (node (lf 680005) (lf 102263037968442) (lf 680005) (lf 680005)) (node (lf 3326221) (lf 1130511270421233712) (lf 3326221) (lf 3326221))) (node (node (lf 6862900449933387776138) (lf 94566456066072) (lf 1071978769453793374) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 1035951071141085228) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214162190496) (lf 1026943873765376072) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473729) (lf 7674512144379207122956) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 8456421400) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 7114244148) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 136354072608888) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408249) (lf 8781650055176219508748) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1400971) (lf 126450682724363) (lf 828753601236353050) (lf 1400971)) (node (lf 8707709976289488486540) (lf 119860190478408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 1116992771602710582) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905775325369) (lf 1130494776672829472) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 14630600715) (lf 7969930279830390702118) (lf 12013756563)) (node (lf 105015777091763) (lf 819749698637578284) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973401673) (lf 1117004870659801152) (lf 5973401673) (lf 5973401673)) (node (lf 3277083) (lf 134704671424600) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 100061329932312) (lf 1044953874094030918) (lf 2214846491)) (node (lf 69823216672815) (lf 900819985864507444) (lf 69823216672815) (lf 69823216672815)) (node (lf 195719848542244) (lf 15034171596) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178833) (lf 7453178237092054122508) (lf 3178833) (lf 3178833))) (node (node (lf 55528894341157) (lf 136347495776280) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 125352782102580) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523735143) (lf 1117018060370149476) (lf 8523735143) (lf 8523735143)) (node (lf 10469179399) (lf 7674584206371291693076) (lf 10469179399) (lf 10469179399))))) (node (node (node (node (lf 1138821) (lf 10470121524) (lf 7305766418486741418004) (lf 1138821)) (node (lf 126456052375714) (lf 109961632350260) (lf 126456052375714) (lf 126456052375714)) (node (lf 1646665) (lf 981890284097372214) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 1130514566540247052) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 1026922976333217803) (lf 828753601907441700) (lf 253969)) (node (lf 16040452267) (lf 15034171548) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 119860459159610) (lf 13893198023) (lf 13893198023)) (node (lf 1153058959936815292) (lf 1103500666968145956) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 84023517546404981246148614) (lf 136347898544139) (lf 1044939578966261808) (lf 84023517546404981246148614)) (node (lf 12886417590) (lf 864785694911365164) (lf 12886417590) (lf 12886417590)) (node (lf 1126021967331868826) (lf 1026926275271098432) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3309867) (lf 1130517869235929162) (lf 3309867) (lf 3309867))) (node (node (lf 1318945) (lf 119859652853784) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 105558888153140) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 125358956118102) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457381) (lf 1044928581433901068) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630814725) (lf 10470121598) (lf 7010501420816051503126) (lf 4630814725)) (node (lf 102816082649251) (lf 123157517402166) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311039013061) (lf 119860459126838) (lf 119311039013061) (lf 119311039013061)) (node (lf 1859763) (lf 1130488178931875862) (lf 1859763) (lf 1859763))) (node (node (lf 927837191354318986) (lf 105561572507659) (lf 127555698196516) (lf 927837191354318986)) (node (lf 106114751766673) (lf 1117019161895043174) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 119859250708538) (lf 123709085556881) (lf 123709085556881)) (node (lf 3285391) (lf 1130500274902138922) (lf 3285391) (lf 3285391))) (node (node (lf 1270031589404983306) (lf 94561490010136) (lf 127556503666756) (lf 1270031589404983306)) (node (lf 105015911276715) (lf 119858310856748) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 119860189904968) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 5534689831825006821388) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453079184) (lf 14631403544) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545776) (lf 109959619084340) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076843046387410583718) (lf 15034171498) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441009) (lf 7453376395475658784780) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13422952580) (lf 1116987274916986924) (lf 7231979443291280621590) (lf 13422952580)) (node (lf 97318390292645) (lf 900825489059938368) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 119858982273078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 1130496975293464602) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027071633) (lf 13691076619) (lf 909828290939273254) (lf 14027071633)) (node (lf 12550824099) (lf 1116987273641361452) (lf 12550824099) (lf 12550824099)) (node (lf 565269) (lf 981894682815037504) (lf 565269) (lf 565269)) (node (lf 3260687) (lf 1103500667773452336) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 13690634264) (lf 7969885257028256448574) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 8486529189186280128556) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 1026930673317609544) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 8781316788803793485836) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 14630600728) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 125358956118068) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 125359358984292) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506553) (lf 828744804740546580) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1206973497100812292) (lf 136347495333899) (lf 972878684917268506) (lf 1206973497100812292)) (node (lf 3288719403) (lf 109961632628808) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 981890284365807674) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445854497302812360920) (lf 1130507970812559392) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677893651) (lf 126458870415371) (lf 7969786166841337839658) (lf 1677893651)) (node (lf 105015777091735) (lf 837764094462738476) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 1026926274868330560) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211553) (lf 16846225592) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 100062672109592) (lf 1044953874362466378) (lf 2080595991)) (node (lf 106115691405495) (lf 123157516566580) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307497681061) (lf 136354073247864) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342673) (lf 828752500785184780) (lf 3342673) (lf 3342673))) (node (node (lf 94569074278532) (lf 819749700650844204) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026930679425286276) (lf 136347495776308) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324327) (lf 136347898544234) (lf 69826438324327) (lf 69826438324327)) (node (lf 102258473893895) (lf 7231871355800711905300) (lf 102258473893895) (lf 102258473893895))))) (node (node (node (node (lf 1204363) (lf 109961632350215) (lf 7969876226739257507860) (lf 1204363)) (node (lf 162730942447652) (lf 15033663540) (lf 162730942447652) (lf 162730942447652)) (node (lf 48933703852101) (lf 864791191127326774) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056437) (lf 1130493676355878932) (lf 2056437) (lf 2056437))) (node (node (lf 253959) (lf 1116994970222804999) (lf 828759099465662500) (lf 253959)) (node (lf 8781505959783715651750) (lf 136354072854648) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 112162669150266) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563509310) (lf 1130500274633703462) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100066162565266) (lf 102265050841112) (lf 1044943977012838448) (lf 100066162565266)) (node (lf 136352328261814) (lf 1008916279237083180) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364418639) (lf 9150620994035402981440) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 1130525566220091472) (lf 3457325) (lf 3457325))) (node (node (lf 10625612834976808763408) (lf 105560230330392) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389105) (lf 1035933474257109044) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288199) (lf 125359358771286) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408231) (lf 1044931879968833548) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1613957) (lf 837764092583575559) (lf 8781397859094644441110) (lf 1613957)) (node (lf 837764100167843978) (lf 1116992773615976502) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638012101) (lf 1117004869988712502) (lf 15638012101) (lf 15638012101)) (node (lf 2007269) (lf 138001058545686) (lf 2007269) (lf 2007269))) (node (node (lf 5435957261) (lf 109956934729735) (lf 7674701308757696561188) (lf 5435957261)) (node (lf 864788446912544912) (lf 136349911859320) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 123157785591866) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3482023) (lf 1130514568553513002) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 112161729118232) (lf 127556637884486) (lf 102815008792731)) (node (lf 9224227824150620029098) (lf 1116987273641639980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490593) (lf 109958277021768) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244351) (lf 6124985642184786214924) (lf 3244351) (lf 3244351))) (node (node (lf 2885984291) (lf 136353133035544) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 125358016593972) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608659657) (lf 125358956167268) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359091) (lf 8781541968785162420236) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13422952580) (lf 102263909990452) (lf 1044939577221431318) (lf 13422952580)) (node (lf 95119232770189) (lf 123158188490816) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982089117834) (lf 123157517156406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2039929) (lf 1130512368456482842) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 15033090059) (lf 127555698212902) (lf 1812127763)) (node (lf 169328347856916) (lf 7379517379178834346028) (lf 169328347856916) (lf 169328347856916)) (node (lf 48934106488855) (lf 9150485886046581620800) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 1130534360165761072) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 125351036878872) (lf 8191327250706466537534) (lf 88521223348365)) (node (lf 35738356211759) (lf 1035922479409578028) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504023779) (lf 1035937873914544200) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7305586270103599759372) (lf 3260743) (lf 3260743))) (node (node (lf 1351717) (lf 136354475212824) (lf 1351717) (lf 1351717)) (node (lf 6778593349) (lf 14630764596) (lf 6778593349) (lf 6778593349)) (node (lf 15906676909) (lf 136354475212906) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 6051252713483388846100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479126669) (lf 864791188308672519) (lf 7010555469509138186272) (lf 112710479126669)) (node (lf 3154468903) (lf 15034056860) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 864793390150582330) (lf 6376005711) (lf 6376005711)) (node (lf 9445854496202495295672) (lf 134705744969760) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85771907383428) (lf 15033417739) (lf 7453367404769078444074) (lf 85771907383428)) (node (lf 135802102669463) (lf 837764095804915756) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 105561572687936) (lf 8120901657) (lf 8120901657)) (node (lf 3211559) (lf 1130517868430622782) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 900822184887795736) (lf 1071984268622544976) (lf 6375596055)) (node (lf 106115691372703) (lf 100064014286900) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307497435301) (lf 15034056810) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539285) (lf 1044925282898968588) (lf 3539285) (lf 3539285))) (node (node (lf 1026915284114751620) (lf 112161730035756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 918836590779252790) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040902830) (lf 1130488178260787212) (lf 16040902830) (lf 16040902830)) (node (lf 105557411430411) (lf 7453250299084138692628) (lf 105557411430411) (lf 105557411430411)))))) (node (node (node (node (node (lf 155659) (lf 125351036649483) (lf 882806691967041556) (lf 155659)) (node (lf 6912663591) (lf 1035922482765021228) (lf 6912663591) (lf 6912663591)) (node (lf 127007083520195) (lf 8486340043499488362550) (lf 127007083520195) (lf 127007083520195)) (node (lf 24696963152) (lf 1130496974353940492) (lf 24696963152) (lf 24696963152))) (node (node (lf 112711552966797) (lf 1116992771199516683) (lf 936849888300892192) (lf 112711552966797)) (node (lf 7449600047) (lf 13691486334) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 981894682412384314) (lf 6375989319) (lf 6375989319)) (node (lf 2056381) (lf 1130496975964553252) (lf 2056381) (lf 2056381))) (node (node (lf 10470203524) (lf 126450951569419) (lf 882806693846089776) (lf 10470203524)) (node (lf 7010591510958326464662) (lf 864785692227010604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644833497) (lf 1117012567241195584) (lf 16644833497) (lf 16644833497)) (node (lf 3408169) (lf 1130534361105285182) (lf 3408169) (lf 3408169))) (node (node (lf 14966595743) (lf 1035930175722176536) (lf 14966595743) (lf 14966595743)) (node (lf 864796144299327646) (lf 123157785034804) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9003074085041038983332) (lf 125358016807012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211615) (lf 828755799320117260) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 126454307012619) (lf 8781623037976501747732) (lf 1597603)) (node (lf 58827831877675) (lf 10470015028) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595147973) (lf 981894682143948854) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023651) (lf 138001058529300) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 105558888153099) (lf 1044931881579446308) (lf 1695889)) (node (lf 4362477613) (lf 136354475507832) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 1035930175722405946) (lf 5436416017) (lf 5436416017)) (node (lf 141303889002688) (lf 1130514568285077542) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143619768341) (lf 14631010328) (lf 882809992917844030) (lf 18143619768341)) (node (lf 32439015923739) (lf 900814491930394668) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 112163608510536) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 138004280311896) (lf 3473717) (lf 3473717))) (node (node (lf 106113677893777) (lf 119860189790232) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171377) (lf 109956934729780) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 1117018059967332438) (lf 135805726941383) (lf 135805726941383)) (node (lf 3441003) (lf 127555697999884) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 119858310512651) (lf 855785094336987158) (lf 13221666949)) (node (lf 24741897609229) (lf 102265051070522) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1116992771199778870) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 1130525562327777302) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 13690912779) (lf 1044949473765752868) (lf 10805715085)) (node (lf 3959857203) (lf 112161729183788) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9150620990736868098106) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 1130534359763107882) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 1035922479140667416) (lf 1071971072872398928) (lf 102815008776339)) (node (lf 12953559227) (lf 1117012565899018284) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976446263456) (lf 119860190068808) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375425) (lf 7231790286609372577804) (lf 3375425) (lf 3375425))) (node (node (lf 3422904355) (lf 126450683002904) (lf 3422904355) (lf 3422904355)) (node (lf 13356277955) (lf 15033090100) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129425608) (lf 126458467958886) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539315) (lf 8781559983183671934988) (lf 3539315) (lf 3539315)))) (node (node (node (lf 614411) (lf 13690634251) (lf 1044957169407737878) (lf 614411)) (node (lf 6936768500368374268044) (lf 105563586281536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 1035927978309894198) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956300009) (lf 138004279803930) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10403111059) (lf 15034171531) (lf 1044939578295173158) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 8412535047308448284716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 1026932878112227392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424537) (lf 138002266783818) (lf 3424537) (lf 3424537))) (node (node (lf 846763051944411276) (lf 837769590141796376) (lf 1044953873959813188) (lf 846763051944411276)) (node (lf 69823216705591) (lf 1116987274044571692) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 13691076694) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 6125012663782550487052) (lf 3260747) (lf 3260747))) (node (node (lf 6778363941) (lf 126450951569432) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311491) (lf 1035953265466703924) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523735147) (lf 1035953267077333092) (lf 8523735147) (lf 8523735147)) (node (lf 3473791) (lf 7010501419716539875348) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 136347495104519) (lf 127555698065428) (lf 548883)) (node (lf 127005875364007) (lf 100066027552820) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597442) (lf 7379562420672666271798) (lf 126457260597442) (lf 126457260597442)) (node (lf 974947) (lf 138001058463756) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 102260353220619) (lf 1044949473497317408) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 10469851222) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 900822187169611834) (lf 14027448519) (lf 14027448519)) (node (lf 2007277) (lf 1130512369127571492) (lf 2007277) (lf 2007277))) (node (node (lf 47832447049751) (lf 136347495776267) (lf 127555698294832) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8486367059599694495788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 1117015865776078912) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 1130525565549002822) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 900825483422728216) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 102263037575220) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 13691240554) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375461) (lf 7674611223571009454092) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 136349911810059) (lf 1044919786011836438) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 112162401124406) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668906183) (lf 9150485880549023481910) (lf 128107668906183) (lf 128107668906183)) (node (lf 2056403) (lf 138004279754772) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 1035933474257109003) (lf 936849888569327652) (lf 1433759)) (node (lf 401425) (lf 1117018062383415396) (lf 401425) (lf 401425)) (node (lf 123709085573321) (lf 1035947773545726010) (lf 123709085573321) (lf 123709085573321)) (node (lf 3219847) (lf 138004279902246) (lf 3219847) (lf 3219847))) (node (node (lf 1261056275853262868) (lf 10469851160) (lf 127556101013566) (lf 1261056275853262868)) (node (lf 1414162721943142426) (lf 112161729626156) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708908190) (lf 112163608674376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 1130534363252768862) (lf 3408183) (lf 3408183))) (node (node (lf 864779649745649808) (lf 109958276907032) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695649) (lf 1035937872303685684) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 136347495776342) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309935) (lf 7969849200743446724620) (lf 3309935) (lf 3309935)))) (node (node (node (lf 581639) (lf 94565113888779) (lf 972878684648833046) (lf 581639)) (node (lf 1351106279510458380) (lf 102265051234362) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 1035947773277290550) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798679) (lf 1130491477735243802) (lf 7986798679) (lf 7986798679))) (node (node (lf 1450129) (lf 125358016593927) (lf 855785095410728998) (lf 1450129)) (node (lf 12550856883) (lf 1026915279751774252) (lf 12550856883) (lf 12550856883)) (node (lf 729157) (lf 1116994970625966138) (lf 729157) (lf 729157)) (node (lf 3162383) (lf 1130512369932877872) (lf 3162383) (lf 3162383))) (node (node (lf 8043492070650799079562) (lf 102258474123288) (lf 130857454469230) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 123156845903916) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 123158724952136) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 7969660049559096819724) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 15034171416) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 136347495612468) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 1035953273654001764) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 6051207677487115059220) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1663115) (lf 7113965575) (lf 7305676349792728727578) (lf 1663115)) (node (lf 8707709974640019669132) (lf 123158725361736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 7379562422871689527354) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956185305) (lf 1130496975696117792) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 136354072559627) (lf 8781623047872106397734) (lf 14161240211)) (node (lf 101717107957927) (lf 7084387488397454164012) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 112163071967296) (lf 8120901719) (lf 8120901719)) (node (lf 3293467) (lf 138003206307928) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 119858981683224) (lf 8781623065464292442182) (lf 2214846487)) (node (lf 69823216672799) (lf 112162400288820) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 125358956970084) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 8781343810401557757964) (lf 3211601) (lf 3211601))) (node (node (lf 55528357404677) (lf 8456585240) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311429) (lf 126450951569460) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927759) (lf 1117019159479009382) (lf 7449927759) (lf 7449927759)) (node (lf 10469179403) (lf 7969732111551181389844) (lf 10469179403) (lf 10469179403))))) (node (node (node (node (lf 1204357) (lf 102265050841099) (lf 7674701299961603538964) (lf 1204357)) (node (lf 126456052433063) (lf 13691486260) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120453701) (lf 1008911881861595190) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 1130534357749841932) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 1035930175722176523) (lf 828755800930730020) (lf 253963)) (node (lf 12819226791) (lf 125358956576868) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 123158994042938) (lf 14966972619) (lf 14966972619)) (node (lf 69826438225983) (lf 134705745002532) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279848181766) (lf 94568469331992) (lf 7969876242132420296752) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 918844286689673260) (lf 136352328261814) (lf 136352328261814)) (node (lf 1126021967331803290) (lf 9150611986836148224064) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3375405) (lf 1130525565817438282) (lf 3375405) (lf 3375405))) (node (node (lf 35736342700049) (lf 123158187737112) (lf 35736342700049) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 119859652853812) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726957799) (lf 14630600790) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506533) (lf 828759097855049740) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155205) (lf 94561490010123) (lf 8781388851895389683734) (lf 1155205)) (node (lf 6862972516324592599178) (lf 1026920781068402742) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 123158994010166) (lf 14027399365) (lf 14027399365)) (node (lf 1728691) (lf 1130491477466808342) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 112163608395783) (lf 1071957877390688292) (lf 1187857)) (node (lf 864788446912544912) (lf 126454307209318) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 1026943872825851962) (lf 123709085524113) (lf 123709085524113)) (node (lf 3318163) (lf 138001058709546) (lf 3318163) (lf 3318163))) (node (node (lf 1270046982769172490) (lf 837764092583575576) (lf 1071964475802632260) (lf 1270046982769172490)) (node (lf 105015911276699) (lf 1026915279752052780) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 123158724788296) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 5682263784414951669772) (lf 3440955) (lf 3440955))) (node (node (lf 1008911880453062800) (lf 15034056728) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595545760) (lf 13690912820) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 136354476015736) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457393) (lf 7674737324360576057356) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13422952580) (lf 94566456066059) (lf 7305766419586253045782) (lf 13422952580)) (node (lf 97318390292621) (lf 112163072213056) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 1026943872557416502) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130743) (lf 1130500273828397082) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 136353133035531) (lf 936849888703545382) (lf 14027202705)) (node (lf 12550824083) (lf 94566456131628) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257321074708) (lf 8412616123096857378880) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293455) (lf 1130522265537675312) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 5771788312) (lf 1044943977952362558) (lf 88521223397525)) (node (lf 35738356244527) (lf 1026915280154820652) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 9150611991234194735176) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 6124994649384040972300) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 136354072559640) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 126458467762228) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 126458870448230) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539321) (lf 7010438369321756573716) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9887652990688889487364) (lf 8456142855) (lf 1044939577489866778) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 1117002669220626504) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1008911882130030650) (lf 1695823) (lf 1695823)) (node (lf 9445854497302812360888) (lf 1130514567882424352) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3556941843) (lf 15033253899) (lf 1044931881982099498) (lf 3556941843)) (node (lf 135802505339063) (lf 981886984891351084) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882073) (lf 1035933474257289280) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244321) (lf 138004682702958) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 1116992771199516696) (lf 8781623067663315697738) (lf 4228112411)) (node (lf 106115691405487) (lf 1026920777309929524) (lf 106115691405487) (lf 106115691405487)) (node (lf 125909316706469) (lf 14631403646) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 7010501415318493364236) (lf 3391829) (lf 3391829))) (node (node (lf 125355869642914) (lf 837764099160358956) (lf 125355869642914) (lf 125355869642914)) (node (lf 1026932878448541828) (lf 8456585268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324303) (lf 1103463281961631756) (lf 69826438324303) (lf 69826438324303)) (node (lf 102258473893899) (lf 7674593213570546450452) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 1335435) (lf 109961632899144) (lf 1044942875622146068) (lf 1335435)) (node (lf 19864535076) (lf 125354795368500) (lf 19864535076) (lf 19864535076)) (node (lf 1477229061658452038) (lf 9150449851752004452406) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 2007267) (lf 1130494775867523092) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 7231916400593078714404) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 14631010430) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1117004870257147962) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884026638398) (lf 134702523793446) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10604437650) (lf 105563585773592) (lf 1044949474571059248) (lf 10604437650)) (node (lf 16644571321) (lf 8412616112101741101100) (lf 16644571321) (lf 16644571321)) (node (lf 69825364418591) (lf 1035933475868033088) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522861) (lf 134705745363024) (lf 3522861) (lf 3522861))) (node (node (lf 1297071879269580816) (lf 1116998268757737496) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691389089) (lf 105560230330420) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608413863) (lf 15033253974) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 855785093665898508) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000375941) (lf 837764092583575563) (lf 1044928582104989718) (lf 10000375941)) (node (lf 837765199679471754) (lf 100066028142646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14564335817) (lf 112162400878646) (lf 14564335817) (lf 14564335817)) (node (lf 2023543) (lf 1130507970141470742) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 109956934729739) (lf 7969849213937586257956) (lf 3288604689)) (node (lf 105564995960976) (lf 819749693805723692) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229187940496) (lf 1026922976736215098) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3514795) (lf 1130517867088445482) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 94563771711512) (lf 1071965575314260038) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 94566456410156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622460577) (lf 1117002666804428872) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277119) (lf 6272559594774731063308) (lf 3277119) (lf 3277119))) (node (node (lf 3422855203) (lf 13691240472) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 13691076660) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 1117018066544164964) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391859) (lf 7674755338759085572108) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1138699) (lf 105557411659783) (lf 1044942875756363798) (lf 1138699)) (node (lf 130303739125925) (lf 1026926278626541632) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 9150611981338590085174) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 1130514567479771162) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 125351037157387) (lf 1071957877524906022) (lf 10134659219)) (node (lf 1387137825643986964) (lf 918834391084875820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 900825487046672448) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227927) (lf 138001461477438) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638221) (lf 126450682724376) (lf 1044953873557159998) (lf 103914654638221)) (node (lf 35738356211743) (lf 9150620983040286703660) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369789635) (lf 1117002666804592712) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7453160222693544607756) (lf 3293511) (lf 3293511))) (node (node (lf 3557072931) (lf 1035953265466703896) (lf 3557072931) (lf 3557072931)) (node (lf 6778560517) (lf 125359358771252) (lf 6778560517) (lf 6778560517)) (node (lf 15906480301) (lf 15033417834) (lf 15906480301) (lf 15906480301)) (node (lf 3359103) (lf 1044923084412551188) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112711552868493) (lf 864791188308672523) (lf 1044931881311010848) (lf 112711552868493)) (node (lf 4228243499) (lf 125358017052772) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 9150449853951027707962) (lf 7449747535) (lf 7449747535)) (node (lf 2056411) (lf 138004279853088) (lf 2056411) (lf 2056411))) (node (node (lf 85771907383428) (lf 1035953265466703883) (lf 1044943976610185258) (lf 85771907383428)) (node (lf 105015642841239) (lf 9150422824656682041388) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426767385) (lf 123159933616192) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 1130525565012131902) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 112162668757016) (lf 1044957173836922968) (lf 6375858207)) (node (lf 105015911309487) (lf 864793387331960884) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074085041039229124) (lf 136354475901048) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359063) (lf 828753600296828940) (lf 3359063) (lf 3359063))) (node (node (lf 125355869642884) (lf 94568469676076) (lf 125355869642884) (lf 125355869642884)) (node (lf 98530627489893313900199942) (lf 837769592020877366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040706222) (lf 1103472078054785036) (lf 16040706222) (lf 16040706222)) (node (lf 109955994812423) (lf 7010555462912068419604) (lf 109955994812423) (lf 109955994812423)))))))
set_option maxRecDepth 524288 in
private def p37402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27670b809d24ea49b474080b9051a0184343868524f63b1c137927f24b2064c0c7818b1e5e393473486b5024e38ca35ac0dd0096493c35a9265013e09f4758821105c6044493186dca4b3027493a828d0d024962719ce33008a47c293fc09d24ea0a34340927f24b349641c4527f9c2e027493a926d1d02008c4248e6924f63b1c343868504de0724758827d009a02e435a80610326063c7978e4d249e0374938527d8fb61baa93dce17013a49d49368e8101721ad4146806104821a0412a823f1d32008c01788491cd201cc36186ab0dd249ec1c4818f1c9a037409a527b813a496493ac6870d0a1a04136827100da0a4c93a5279813a1a1c34286810142028c0528389056a0314136927784e249d60e5823e8a570614340867f0a6614ac05981ab071149ce24b85328eaf1f643ab5271826a027c375926f8fb61b42936c1850d020a341d08388813b027477b4469813e11a4379526b8d0219fc934c06b02a114b634386830d020e141c6828d07790276340852d013a3b741ce838901460ada933c681030a0e7c1c4409da4ae3b1c04e82431d32091492f8e16a4cb1b3c931c6ab24c31bcc0cc525f8082497606280529093062c91b470181be0472296c0a524ae3b1c04e828d1dba090c74c82451c2e010402942298dc21eb4380409d90923bdc1ce8edd013a14b434081e11d32086c758822905e60e32424c09d0d020e24114c52d052e0a347588edd0436078474c409d8cfe2124422809d24ae3b1c0518193031e062c0c28f2f1c9a39a406e82291e3247b478984e11669496e3f087bca4b30e7477b52578d0207de03681f6a4ab118c22c51dd80de477235bc6b70e053c2601b80528f4b1f8c36dc7dd0f491abe17a811c870f032415d41ff8d0219fc35741f7852608ea04ec6b51d02027473481751c9a03ec77b41e183ee00640ff40fb8d020bd41cf8384813b1ad4740816b013a025c04a852d070e1a0433f806b02a205540ab8159002e008c06c80e71c66385c726802d00e61b0c36386ab0d661aa436d81f91d3207ac0f080fb002604a41ed8f2b1e12494e21d80588d6b05ac340867f02da05bc7348e4d00d61abe073815488d31f6436742299cd23a0492780630d0e1a0433f8b4515ee08a4500813502ca058c37586ed007e023435786b50da21d9c224809f0782030478484691e45494601f8088a49f19fc24384831e2647b478c452d8a5a493490b8052a49b1a04925c0a3014a0e32924c297248b0724108452d8a5a3ccc22192448f6f1f9c30486bd8d7a1eda923c51b0a95491690b8058a47b0ef41c452178d0a18b430e803b007a1612360c641244e1a6a296cf33247a1b0490b8f2b0d06189430e92230cf216ec17a8e4d0a5a2c0c49d82ad02563b74740828d237d14b6795852d1e46106c20e8f131e1249061e3840e8a5b3cac342862d0c3a4904789852d081e1614921c01b004e07d2920c4191e1248fe01e91b0a47b19fc3608b46a477031402b52178cfe485c2e08b46a42f1a0c33f86250c3a19d45a346c1a42e1b0291cc4a308d948de340867f246b01ac0aa46c186a61b047995233893614ca360ce4d1e56464c5b29233164e16f45b085570c8619843e586c10f36163426e8b3ea4673cac2798b3ea32719048c9521785ea3bda1c3c67f16850e161c380af0709480e90b873283ab074c0ea86388fab0d3c90146bf8d7e1f52913d2270fbd48c603e8474a45f190434e5211a4221cca916c2dd24571f34914c7dd0e451aee3e786bb0e960e4a913c6c10f96198a912c64f07fa1392911c6570c761a8c1898678a4434784014521f8d821d1a90ec64d0d39486e360874707291cb63f0872c8e4b1c941ca86bb0e9548663ef92178fc21c8290ac10d05d11f063e08618a4270c4c1c652118fc21f2a907c1ab0a99483635d873105d11dfe3f0877ea4171a0419f834105aa08e2904c7d10e49481e01180250acd481603e81a902c9480e0d3807d02c9480608684e6a3ff18b430f91a4a3fb0a4c11b51fb852208e225fc6990c0e1f7c3f087b0897312e405384bea3f319341b082e6a3ef005c01283f2a3eb07340e591eaa3e70cfc8f5806d03960a4c11c425b8396096c11b51f1819e014a8f7c44300b147b60378495079e117233ec6a10cf90d0e3408349068547ae3408342a3d30d3434a51e78eba47963d686e0a3c702b401451e1839a073c31c51df892a102a8eec49708b9476e33a86550825476606a843f00a9475e0668183035d475624f80b4a3a7039426451d18caa19ea8e7c0cd030606c28e6c0cd00a506de066843b00a903fe06f80fe836706dc05181b2a397110402b51c98a0219f28e3c63b0cf947163408ccca387033c02b51c1887a015a8dfc0d3237b0eac15f51bb8fb21db28dcc28f0c01150e2a18694a36f14e434a452d891e108c1e3840c8a5714b4058852aa36b061c29d84910a5d46ce247842d081946c6068843700a946be247842d081546ae2ef91aaa35b3d6c0958faea35718bc31091a986a21a528d3c62f0c4246961a78694a3470a5411d51a183a208da8cfc6610ada46763e687918fba1e428cdc62f0c4246662ef8694a32f12bc25b80b4a32b19042dc85e32327198434d91918f96463e3f087dea31b191427b8662a317191c33151898cc6184416d5187855618328c2c2cd06aa0ca210cc1d1052208628c1c2ab0499) (ReplayFast.packedGroup 6 0x4bac70e52ef8d0e008c00b80e125de07d2947c06b0d0e19fc3418681053e0ee40c08155251e0542977c26502d11cce978864d059a4bdc97c832b0e661cdc3f087d10e421cc416d82e703d6081c977861d0c5a1a1497e92fb0cfe370a97ec67f1b794bee2dd8580a5f319fc5ec52f78c9a19843e687dd0e6a4afa215c42b09754bae01d92eaa5eb212492692f3802e014a5aece19073e393c0938e3500762d72978c2cd06561ccc3f0872117ee27bc973c0f905b94b9697382cd25c94bbe33f8dc8a5db19fc4ea52eb824e473473a52e98cfe3142973cb79058e4b9619587330fc21d1c971c2ad0725486e90d87328f9f1f443e746d78dae027a970ce5b03fe38fa96fd26d24e94b763c2878d0fd11dde3ee8776a5b70b1c16e52d9847e3ae296ac67f0d0232c28e2c38f0d024b6496a91c4a5b34b641aa83671a454b66635835b18394b5e1c9921fa43e1cca96ac36118114b4e16382daa5a33bec2428f06a59301ac34092c8a59f062c1c652c9847a08ec01180af246d4b160c086b483ff06240ff52bf859a0d9c195415d818e057295dc4930bfd1f7e3f087df245d4ae672a85cf1cbd4ac624f85fea55f124c05a4e018072380291ec0c5253147be14d85fe9c3f03844244e13839207d2700c053014e17fa357c18f0d5d1ace0b58e01002e4a4c70986af0d65384e1cf80cd035d38068e686b316bb0bd492680528dbf0b1c96146b3a56238d40b68e368d57044406e80db1c3103ee04e80fb009a09ec36f80bf25762d74033809f0d9e1aac36186b3005600dc01d927524ae214410d80771c01214670f92af1c0d1ace42886250c5a1b7c04e80fb25762d7402680bf04f6019c04f91ef0b721b4c35986ff0d0a1a0430e805300b2028c052924d018a03441c482e324ea0c4c92b92bf0b8610f42c281f5037208242c58ebb1c26091491e51ef813a47bc029805901a210cc95f51ef813a47bc219842d257d47be90b801b10a21a04316862500b6028c05280a7249a0e2420683130b9616c25aec09d16ba181495c4b5d81f6214404e86850cfe18b431285b9258a2d748f7806f08ba116400d83c924ba11d28f7c6051e2938ce01d91ee96bb1a14340867f014e02b405880b300a60e341c4801b006e00ec01e9217062649d423a85c308b64af47198b5ca58b2144312862d0b72027433f80d100a6016c00a801b006e00ec2209275257a2d74719848d08b94aee33f847708fe1214245848925723c3c0c98532a57319fc8f68f1501a210b402d52678cfe3af48f68eba8dbf03ec36f809c9d5707042c582089cd71f2437f4e33a5763a4270fc249048a3a1a36fc6df030a0e7c06681af00a64a4c00b92368dbf1b7c02980d10c0a39e236fc03b043639aa07dc09d10a21a0436f818f05ea03ec1c680ab01660a4c74d811d03fe1a1c33f802501be11740b18ea70b9e2a6a36fc8511c66387c04e867f1c721b7c0b7817d1cda3ab48da92cc9c671a0402f806300ca394c74d818b1c65387e05b92c48dbf214471c92b900960274964827b0d0219fc04f86cf0da61aac35986f30dbe387c736818524ce0e7c05280b3070a0b8c9638533036a3ab426d8eab0a7e4b363028ea89c3f4b34093812b1c3e3aac01c805908863aba966d2b900961a0408882e3070a0e3c0ce52cb80324972964c67f090a122475391ed1d494b1e025809f24fe0462962c0bb1e12380a95cc0d901ba4ae2961c2db24060caa960c7e10e654afe3028f20a57b162c78852bb8482090c92b8ebca573212472952b785b64ad69158660a56714cc76252b182de05d472752af84863802391c72305b54ab6753858b1e151b163ed86c4a557463c3c752a99e1a4a8478e525b8c32496c3c752a78bca372a952c7db0e1d4a8e0d583bca543126c7394b5d96ba179c5b0529f82da4a7604f807525371b3c3ec86c2a53301a401b8088940f281c51081ed15554a5e3408cc90bce331294ac05525271a1c01b803902cd3bc62468ef0a52312142448f0a8d731d8404f86b90db14a36369809ea50b0efc04f84010da649963e4875a8e071c0c3c5875ea4ab01340278ea49de301a433f92549dcf0f0c27084049ce719fc2994e33a46e0a4c011823e9c1f19fc24284891da247b476741ff80d607fa428ce3324ea495c9428eb7013a4a1414b86870d061a04032928d10a20ef41c2838905c60c0c051816b0326062c71e8e7324ca049c02980391c4d2146946809d1c664a1493a82970d0206141c4838d05c60c0c4288e0e9dcb00ec8e548519c7a4a440ba80dd10a13876029803900763872428c04b01760914140806510a23b9c05a8477013e1b4c35986df023218147758491091e3bc42708ee49dcf03543028eea90a301bc42885cf1dcd4a4672c923724d64a3e00b81a700a54a369428ec8a51700e4029528980de4a1e24680b4a50b0a5c179924d249e0842941d27f013d49ee93d809ea5031f2436f526584f638f47398e590096037405f811124ca49fe36f87c90da549ee36a91e5022149e63028e60a4a3018c0328e549c6749e4719415d80d2057492846dd8fb21b72719c0371c6549e60518f08a4cb38f4778804b0916027a931c29705e6084292cc0a3249f006402946ed8f5a1bb291ec67f0b9e2d12719c2970d020e3417980530d0e1a0c34080a3018e48f204ec09d24f23c2235ac15924d5027604e80a924b1)) (q (ReplayFast.packedGroup 6 0x4729b9c38f093a49549e5934126e6394a9e5c49d24aa3a8c9b9c28f03824dcc104532b8da21f6c3758eb9272e3952986d30d26560e7418653c988ee120499b8ef8a78f12649c453c58a663c5a9e0d3c11c994d6e7688eb50b9e3b7299cd33926b63ad29e1c065258d4f062e78e3aa77f3b1c2c58e9aa77b19fc342806900de232e23888caa7770a0c74d4e4782f605fc72381ff1cc94ede7518f070cfe18b431285b91df2162c6e1537d8f761d443a78398a68f49f43ac5335a66a4d1a707ce0f1db94dee9bd8ec69e1f4df49db93b927764ef49a98f0ea77b3bf42478ef8a7774edc791848f1e254ee675f848f1d754ede249849d1e193c3e33f86811e1e3b1479791ed064a4d4478b53b59c3206729d9c3c308954ec633f868119554ebe762849b1d754eb60bb81791dfd4e867838ea30cfe18b431283fb27414eae06b93a4a7531d649d3c7db0ec94e960368289016911660378458a7473a6c98f8e02a74316e42c58dc70bce370a9cfc759273b1f6c3b28448a737384498f8eb8a733029c3188625024606d41d58308a72f047c0bb806301b204d293fc09f24fe044a9cac0c91e294e4e33f845d80de117294bc681252e17b466653918d0a01c423886811937327465085f519354e3e2e78c08a6fb124424d8f0c9e2b0a2c05a4ea99e2a3c8c2e78ea89c2f3b1c98f8e169d530fec31686250d024df4754533785324cda9c6c0a701660aea9c5c49f27130a642ff5387893e4c729bdd37b1d7d4e160598532a70709e41418e9ca703127c299537f9d5a3cbc31686250d023c3c9bec5b9198b162c662531f85124c7a783c09d1e0d4dee3028eb4a6f3029c15f53779e3218b431286810b724ab466453758d061a042a58cbca6e716242fe5371893217fa9b7c68100da0a5411f80270cfe126422e536d89264dae14a85fea6cf39349b38f06a6d3390475d8ef926cf037419281388db31b6404f53658f921ac29b1c0a3015e0aea099ce4701ba04ca95cd2b91cd1112e2e7844aa6c319fc34b8a9ea69b4d3477f81851cf54d7e192800f02714d761218b00a5234a4478984811e311b3e367809ea6b74ce413c8eb8a6b34d6414282871d454d6675882831e0d4d5e33f8eb926ab1a5c6e353538cfe1a0434b832519694d462e78cb0a69f393433f862d0c4a1a041178cc50e1e16e43ed91ed0da2390c242809ea6674ccc04f534d830e064c73a534b8fba1efc30c53499cca061c72753358cfe1a0499a835506c232d29a3c67f0d023054684836718e94d161e383f2a687179c6335341864a0dc299fc0b1267b02bc2ff52d9815e02a434081b903824b6299dcec7261e3a62933c68300ca01840338e071d7a499c77884e10a96237299cc27f04ea3b2a99bc5ab0c054cd633f868118aa0d6c60053338daa4cc63d6873ea65f02bc15f532d8906027a995c681051a4b3a937c013013e49bc35647158f161c52994c0df264d4c969928e68a61f072c98753278322047a992c3251d8d4c8e06f93228eab1f243aa53238306047a3b0c7450ec14c861ce82bea63f01a4340825704754c7614785fea637054498cd22b25a54a6e94d809ea62f010412e9315839607d2989c6d1013d46ee04f84a923761b3a988ceb5064a3b2a977c06d25dd4c3e340806d04aa08f2931c1c924c508ae192822aa61b1a040c5930b851a0e22984c0af1c014c1e032822a8e471f743915305a46e03840b45303854e0e62980c35b07254bfe34386850d0209c413792fd851208fa977c68125dd4bd63ee87349c334a0437b4e0181460afa07dd2f51cae03ec70c803900a602940688e011cc2181473452fb8072473297bc2c724594bd607d8e19249b00e48f84e59858e0b7439587510fae05425aec0d3057d20363ba87450d99202624786df878e102a365c04502051aae38a878b0d950da63e7874a83bf0d6c36f40fb81f603cc974868702ce4a4c92e40fb83be03ec3408b8b17ee2e7c4b08e5906b60c7c72d82f51c6a04a473386731cc5077e07d8e5903be25841b48e511cce1aac1d580cf1c9e016c09684431cc51aae34386831cae086c4048e5283bf396407980fb0d0e1a0c0ef83691ca207ac3558e570436394c733880985f20bcc71a83b90252033473186e18886016a355c6870756033c0b18053242e2ab21b4ce5901e62d7492641df8d0226240ef8e5306d2394436f835324990da60f5821b13c2395c90b91f083bf202c3408989101a20244f78e5901f603cc17182f905e638d472d817b0d560da437087ad0e26493472881df03ca08b472a92ef83a20a4411f524d8d0e1a0c977924ca5e31f340a852ef81e61a1c020816725d7288c974c0f9125d03ee07d92d525d20d9c97552ed85160842975c67f1b954b96393870b8f721c2a970c017006e05a40a952c381c2387491b528f88d2066a93ac7ad0da9493602980cf019a0ee270ec0a325151cce06f81208d7f0a3c95d46b58d7e1dea296c28b248903ee96a80fb25d10546320866081f74b94166873303ba03ec9618b9e81f71ccc07d8edf02a239640c2926d10921ad4011801724ea07d20a8c52d0316396207dc68102a20e7470e838d05364bd407d46b38b7616c207dce570d6603ea70ec151249a0e7c39981dd0316063c7278e3525da049c70e41518e664b8472d928f1d960eac975806b0cfe1a040aa92ef02a14bae0ee80a325da) (q (ReplayFast.packedGroup 6 0x9040dc8cc5199a3a9471c8e6d27463a0c1e180dd005e02e403b4ccd85ca4e747254cc5998a4e747574cc59c8e4e7495e48858c4a18b42dc8885273a33147574ca38c4a18b42dc939d1e65232e657805501624c7405180af01521a0465188cb1cc91cfe312805501624c7431685b90c621cfc7538f19255a3334631c3111c860b949a18c62999b1a0c0c181910a963c5c34b8dda8e7f0154058931d26b2189431685b90cfe18c43408caf06221cfc0c38ccd00e24c7c6fd8885198a4e8c70bc32526a133161728cc5064a38ea442c681110a0c949c74dfb8cfe1a047588e4d264a0b946004ccd8c4a18b42dc929124aa1a1c342847102ca33346fd8e03272228bc1b38a869bf71a142388dfb1c8933363408eb11c9a385c172832517f91cfe3188625195e0c4402a80b1263a328c732931f0e7d32be02a80b1263a02bc0548681030606446668caf1ccb4d5c7624e1780c63c8c70b933b1d0202f4017929e9c8310cc02b4dfb8d0a11c41728dfb1c824e442c583671b1539167228e478cfe313a722cc3b0bea30fa02ac68100aa01b41448caf995e08fa71ec0d71c6f124405a4caf819e493a606c68100da0a24465d24f047d01de03b801326ca1b1a39fc68508e219fc3408c951aee0d9c61a46ffa53601da02ac0550dfe03ec0bb93ad1df63ae478392a125511bfe37f8e5b270e391a37fd3872759015633f80550dfe03ec465873f181a3bec78380cf0b9e3b7c6578e370a6619fc94a4e3789364dd2657c0cf07563c2c0d74c0d8c621894188867f0d020c946578ea71c863c641728c0d0d2e48cc78b4caf864a18c431283110cfe1a046578cb12782173c1728eb0995f0c9433f868118011cfe46586ff0e7e4ec477d473f8c4a1bfc31685b9119603ec318805506221a04192873f1d4e390c78c92ad05ca301a39fc8cb0dfe03ec318862500aa0c4439f9251194639cc2488cae945328a41b08a40995f0c9433f8681195e3004312862d0b721a046628eb10b9e471475083ab18f9331634082e51c8239349e08cc4995f0c9433f8681196230042e78eb124aa07041728e411c6e391472693c10b1603049a74ca3864a18c4312831119463332465c6ff0c62189402a83110cfe3ae474d8e3b1d8e0b9444292331195310601b8056919719fc762869718a9221633f862d0c4a3aec2dc93bf189d1bfe318862500aa0c4414786bf110a396c06786ff093a4ef405a46ff9ca638d4172867f270e397437f8e64910b01544428c41093a1afc147867f0d0a033c05a80691195310631886250622494433f9255263a4e1c23b8caf1df63a8c77c8eff1c7e0f0c2708c41040e4e7c2024cafa70e1afc19291cf194719fc34093351802328c1d58983021a38f2442c28f0c621894188867f1d723a6c71d80cf05ca32bc24e8885016932be71d867f270e3aec76286ff89c2310202ad32b00aa1bfc07d8caf1d524a84067867f1e5e3bec78385cf252b4ae4216929515354ae633f86830a9636d2797c0fb064a4a84067867f0d024acc216929514913aa67548f2f23af4e5c8eb4f2f8c6218949cc4ea99d524e8477c4f0ba526014a754c67f064a3aa478c93770d2e4f12754c67f0a66333619286811d52173c666869726fd3aa6312862d0b72033c3418f2f275e4e742a593ba81f74ae407d4cafa656015437f867f0c5a18943409375254216e47548efb1d4e3c2c78c83250b1632ba754c6ff24a201549ba92a10922146c39f8ea927614aa62e793b69d53495423b867f0d020c947548cb10b9e3a04060809f026f1b443ed86eb026d3aa675492a8a6eb4ee424793cf1df63c5c78c83250d2e4dd29e7c6830a9619fc9dd8f070b9e36d29ddc67f0d020c9465553b9814e18b431285b909424e749dc8efb1e2e3c64192869726ed4ee69dc8eff1e5e0c942e7937ea7734ebc9d8d3b70b9e3c1a9d7d3531e654e7622085c5242e015a9ccc3ab06123afe8de811c8dff3afc37f5397a5264732995c11f237b005c8e64ebf81a60a3c3188625024646f418446ff8d7e1cfc75f8e611c9e030437f931c9d7f4c7435f80550e7e127c37f8ebf25670c948e7c6830a964ec275fcefd018239d202ac73f24a219fc75e8e551d3601349958ec7090a4e5c02a8f0f013e3afc06786831d8a4d5c8e6805b252610b42188545239d3c3e33f86d50f5a1e249598ebd1d8e12149dc8eb880ab3af476384851d36013439f867f275e027c02a8ebfa36a4e7475f4055819e1a0c762935707f6123c78780bd1c0e00dc02a84310a8a4e629abcec70c5a189475d85b9277e4d5a9d7cec7090a3a6c02680cf1d721b4c36a87c90f5a1d6c3c493bb275e0f0c9df8401082a01549e6c017023d4eee24293b8a72f3af49958ec7090a3a6c02680cf1caa1cfc9288e6f272e4eec04f80b91e12381a9ddc67f0a661b543d687891d8e121475c8ec527731a5c29153979cde3af476384851d36013439f862d0c4a4e5c04f80c11d7e4ee4248848f277e3b142dc935680bb00f402e53978da21f6c37593971d714cae067828f265602d400e811ea6573af435f8ebf08f23a6c026873f24a21274995809f273b02f47039373806e4972995cebd1d760f0c23c9251273a1b4239fc73f04fe09f4751473fa7763ae237fc49d24aa11dc928809f0da61b543e487ad0dfe1cfc9959373014e4f2e14782bea6e7029c9b982e325e6) (ReplayFast.packedGroup 6 0x1a0c2a58681009e3aec19288908bef127499b429d8d0e04dc067828b25de1a1415d815d9e1209ba09bc03b23e101560ae813700aa394c72b8885043639420aec1371ca6015472b815d053a17dc73492791cad1ab603691a282bb015409b8e5b0d061a1c1dc8e531cae393c1c8815d0bef034410d8e511dca399a0aec67f0d06152c67f413780aa04dc0ae8ea31d96221410d8e8c82bb04dc02a8efb00c639d40b6815d25a23c0c7658e75017e3a8c0268277013e1b443ed870f1e0e148c06884410d5a015c75c80150bed1ab613b81c10b9e08b412182451d1a497c70845f781a21a1c342868108823b9402b8019006e09c411e45239e0e3b2c3028efc82bb3a8c14e815c864f00ec02b429d893e4cf4739415d8d061a1c1dc815d26da3b2c1568eb901a21a1c33f86850d0231d46828227161209a47728f0282bb39d40b680631d9602fc02682771dfe120c04f86d50f5a1e242f186830cfe1a042a592b9195636e4290864b0d361f8c3ee87350f7e057419482c717a505762e883270986186209bc055026e148c0ae85f7119619fc8da829d259a19fc8da88851c850a7614e81870c5a1894340935b2622033444d80b5252e126c2dc415d8a4604dc02a815d1e323c5c34b85f7110a31f20aec5230bee015409b8523119619fc340815d1c2e3b120aec055026e148c0ae88cb0c6218949a993351d361ab40c183109197232c76e415d8a4601540ae8ea71da222146314c7d9d223b4434386850d023af4134832526b9057629185f702b9232e4428c7c8bef01b434080cd110a014c00c803725fe08f20aec0550a4604dc0ae85f711961ab474d93531d59232e02a86870a461a1405181830342232c442826925311ab602a81370a4605742fb84850d5a031c034813700aa0a7433f8681016a385c732848f19891ab602680550a46057409b938302ee018c6518e071cca02ec662848f1e1e027a2fbc6870cfe1a143408ec7264a22141348e9904862bda0aeceb502ba3312291c5f700aa148c0c886ac98fb38e475846ad8c62189418886830d0e0ee499a45238d061a1c02a83b9026e388c74e8e711c1e3b7476c804d0a4517de341868700aa0ee409b938302ee19fc3568ea71da23c6473b804d072231f46fd8f171c8a3b4473b80bf00c61a1c0b28a6714c617dc9474dfb9e3219fc71a4c7d9da239dc1c88f190d061a1c1dc86811d7a0c9463e85e719011ab602a81371bf61ab47118e0b0cfe38fc2998eb109224b3271fc67f1c7e3916299806d0d0202cc248823b04ba390e302821b1d2538fe33f853300da1a04059823b04ba38e610d8e989c47015409b93731c4538d634b8d089c471a0c34383b902ca388c34381651d024d8473d4e23872219fc52d46ad8d061a1c1dc938302ee018c33f8e9d1ce2383c76e804d0a463b647058037018a14cc026849109363b4c76786ad0786162c36987c90eb6015c20a84009c1719fc9c28e0380da1a1c342868124ee08ea291d38302ee018c33f86971a1227640cb8523013e49d43c441378d0a1a1c02a813700da0a54340823b047e072c965827098c7086c7484137a67e04da465c0551196328c0ae8c6291971a1c342826d0c621894188867f1d6a3a6c71d82e511962b8a09bc055026e3af41928e03192a32be75e8ed10d0e19fc342868104da32bc70a4e039d7a0c9476886870d060ee473b83910a7f19fc3408c74826f015409b8dfb0a7e057464a8ca3864a0154343867f0d0a1a041368caf19450576192867f0d0e1a14340888504d23a2c57b82471c1600dc0ae91b123b2388c76684d31dad14fe33f91b5270605dc75a8e9b1d8a01342418c950cfe46d476280d500c6381c05d809f0daa1eb43c49397036214fc2908ec309b6136471d8ebb023e00948d74dfd8daa027a6fdc6830d0e01541dc9373199b1a1c0b28ccd064a19fc3408a48999b19fc75a8e6f0722296a09bc055026e3a6c1928ccd192a3a7474d86870d0a1a0413684711c0609145794ccd826e3a6c19280551d3a1a1c33f86830d020ee4736839118e904de02a8137198b318c64ac0372399318e342847118c60c9464a4caf848a2bda651c6870d0a09b433f86811c16232c57b4c958cfe1a0464a4c638d0e1a14136867f1d6a2ca4465c851110b00ec8e6413780aa4e0c343867f0d060ee49c0804d02ee018c03b8325026e1cfe3568ed31cf23c7405f932c8d5b11e404f80c3018239c20dcc0df023d01de341854b0cfe3ad4737839119fd015631886250d02015405480af02d601dc72d8e5f1ca6019c0268283267e03ec734930f263e08ec11f84851ca237f41208019005e1bfc05e80b91cc24d247278697030647641888e351cc60b9426d8c4880ef01540dc80770162028c316862500a6016c00d84330b62104a0dcd33f00a901de031805502d602c492a931d25224d6403b8efb1d463c1c77c92d90786162c0dc8e3f01ba1cfc2e78eb927364c3c746802f00261ab43ed86d10eb2027c77380b926991cfe058931d276d06e675180b1263a3c1c77c858b0c4a18b42dc86870cfe060c9db85cf1d724c7c0b28a9880ef189402a80b1263a18b42dc863100ee3a9c78c92ad18c602c498e8f19255a189431685b90cfe06449aa8f1680ef1cfc02a80b1263a189431685b924aa018c05180af015218c43408caf0622232c0c38ca3110a0894987823b047e)))) (q (q (ReplayFast.packedGroup 6 0x38fe0c98e3e9c8f0efc1ff4e458d8a1bd2721c49b082538fe14d91d49c73126c2084e358046040a711c2c70651387606891ca9c330fd42ed84709c2f123c2054e1185b648a4707c7490725382e26d81991c32044a700c4e1023137ee3679260999b47d40fa4cc586420e0a657d1e103f9328e358872098fb00ec029426b877e1002133c26b0d26099a631c15f011131061f485db23fe15fa082c02302091aae2bd81e0845b01cc355822c981b1d3c1ca43cd879a0f2c31c47e185360e2a3eec72d0e411f6606f8e1d023d0c3e33985c8860f0c1c315830e8e071c0c20047d18e264cc41b846ff80c21bfa3e4c0b9253d08ae032822a8f8f146c93347c580ce4eca3e0c04f1d551ee62418ee68f5f18ec8ed47ad8d0247ca2fbc16f0bed1ea602281f48f3f18ec8e4422d80ca08b209ac063026904e603181388803013c200407380c201ca1ffc04f07fd101602784048807013c2014209809a082208cc04b0231044e0258112822b012c08a41178096045a088c04b02211126033844880eb018403a407980c201e2117c065045d1e4e3e887c08f1b1f443cf47838fa21e0a3b1c7d10ec51cc63e887308e131f4438446e78fa21b9a3a8c7d10f251c663ee871880271f2400946cf8fb21b3a354c7d90d511d3e3a8874e8e771d4439d472b8ea21caa38fc7510e3d1c363a8870c8f0b1e343c2477b8f1a1dea3d1c7b90f511e863dc87a08f2b1ee43ca46b18fc21ac23cdc7e10f451dd63f0879a8e8b1d143ba478b8f161eba3c4c7ad0f111be63d686f88c331f1c30c47c38f8a18623dec7c30c311ac63de861880271ac400946a98d52004a465c32502ee09fc1b8489b80da47ea449c06d23f919f631d867c90a318ec8e8425b80da096a22ac06f08a902460348090811b01a404645818c7a160222bc06f08ad116e037845a847f01b411f423780da08da11cc06d047108ee036823a8fb701b48d0423d80da08f219fc681067d19d631d86748a2b19fc28a45178cfe145a28cc67f0a31144e33f8512811701a4045408980d20222047c069011d15fe31e857e8b0f18f42c345838c7a160a2c2c63d0b0919de31d86768cf718ec33d46798c7619e21a2c68106890d063408340867b1a0419e414f80d6053a0a6c06b0299054e0358152823b111c08e413380da04ca3dfc3cf23bd1dae01d91c28ed3034477241b7807a06da3b2c5db0d291c060c187008eb71a9c34a47418e4e1c763dc871c8e7f4ba45c5473d8bbe09a239ac1831d7d1ba6352834d23311b562ef846c86e74ccc1b946d3a5021cf2368c5370c3b061c29843bb8f161d021d9c3bb0d1a0eca08ec0550c62189408e81ff261904760678c0d00aa4dcc08e926d0d0e059433f8a9a82ab1d143b5411d80aa0474343926d02ca19fc34286811d6e29241138a01026e09ba08ec0550d020a341ce8e01071103ee36187d90dd1015602a806b0cfe1a0407d8181237a055207dc05525860474343805324ba028c07d45f781b6049c088453f84de032415f45238046496491b444b8146014a0aec06b031a38f2099c68125f9047601c806b0d0e19fc34092e081f705a4935407783d6467a02ac05525de01dc07d82990bfa166c7334077823a015403b815d1d9603349778eb90d0e1a1444280531d1a09a401b9293007a090c29f411d80ee047409991d70c62189418593348267033430e86250d06016c0299293036606bc18f8501030e19d42208544823b01dc06686d1064a01549778523267205dc92886870d061a14340838f076a221402d805304d2006400b8037252617dc08e86d305c64d043a0878b0dde1da40998ed110a227da099c1770cfe04cc9af91b50daa112c9b346d38c3a18b43128683063608542df8675086216ba099c32502ee04cc9a99366823b060c17c811c8bef015403b80cd0d06148c34383b500a6485c01b801900b6105434292ef110a09a41c786d1064a4ce40bb9251053217dc10982110e6a162417182f925624d0439e87410f921e2c3ad86ef026632bc0bb935f090610049b446d180ee01549778523019a3ad43438685110a014c1348037252600f4428853f88e627f2291c07700aa057697786870d0a034c442815d01a60a2c15d429d830602d203bc05525de49443438685053a01dc77d8ecb1d7214fc78385cf0a4603443688057007600dc949826910a22822368c4411e05148e03b8efb00aa4bbc928829d0a4614fe9e48e7502da3b2c05f92ef267217dc77c809f809e027c36887db0eca0f0c22440778d061a1c14e83b900aa4bbc03b8ed11cee3af41c883250a7d01de02a829d0d061a1c1dc86d300ee1cfc97787be912307240fd47bf864a14fc96a935b0b9e0e4474041f9839207e239fc0d10d061a1c1dc92ef26723ad47638e6f07221cfc2168c410d0e19fc0b28a5a8e7f4bbc75a8e6f072202fc242817724a23aec027928e8dab11e42428f2280ef015414e86830d0e0ee497786d326f60c9436a807700a619fc375c0a3014e14ca03bd2b300ed1b4e02a829925761b4a36ac67f0d024a4c52446d380aa17dc14c829d0d061a1c1dc817725de4ce49289389014e127c66680770daa00dc39f86d10da61f6c3e486eb0eb64d7c2fe92ef0bee1b542c4859b0f7e105402b47bf8f7e100478847bf890211e478647358d02013c449883d03ce3a3a387c03d00a50a7614e80548dab) (ReplayFast.packedGroup 6 0x44a9edc55d0b014f662e585c90aba16123e4c0630f914f5e2a8856a8b6f48a417045b38b6e189c2d9506982de41a29eac6410d314f4e2ef808708e94f461e18448a79f1c8c3e653c983d64b4a97bd2f70cc94f160f68570a75f0d2c9d752258986489299bc65706264cda708c2c51c214f061568398a77f07ac9dec8af27774bcc16d514d841208a408c513ba276162c8a64ee58d023b929dcc5ed0d314ede1b0921d27670e4c9d8c74f0fd523d61a888f4a75f05140b153ada4520b729d1c34707714e862ae85b4a5671a44959539f80320842755c1711d554e76167939b86920cfa9ccc189023d4e5e1df841907fd48ee01b923aa4a700f49295391893a1032301c0a7014a180a9c7c3c908a94e1e0ea8210a70b02249c1c34b0d294dfe1eb8638a6f709f41045377835a12d42a5537586a205940b480e124694db609884470a2d4da63cd8720a6cf047c18848ff868e23fa9b2ca1f01f224aa7f5cfeb1fde13747e751e98d020d1c34a4ecb8c86197a3bec6a523d1184e01c80588adf0f743be84d70c26185c2b792f305b91df63bc877d0f2a1cac765536187ba4d7e2a9856aa6bb4d743ca856d0c1e1854330922b05bd4d7639387d305be1844330535b830a48ca9acc09d053617f29abc7b30c194d56349816502c600fc04653338aba4cca8e1c5810afe01248e151cf8bce154c8e785d2a6a7154c3c7879b0ba54d462f285570ba54d3e1a885df010e09b29a6c3e507da00a29a4c36107294d0e0218090a6830ed499ec29f0c114cee3a887b4a673195499bc6a30ced4cd691482de9c3301bc0348021002a386423753338b7a15fa7c3c2491f0d4cbe791824ca65b079c2b8532b80de01ac28b53258962153298fd18f0d354c7607c931185ba4c3e39587d70cc54c361a692ff8c7a177434a52fd8ada4bce3ca8726a5c30b1416e52cd869e01a403592cca5b3079495bc2c5256d4b461b39192a59f154c2b652cd83560592965c069003a005403592c38206059a95ec65324294aee395877ca573005400f81f48b27164c31c52b39d5209ba958c227065e1754956c7a30e714aa605580a1057d4a8600a801f03f5483690687e4a53f12f4238529b8f261f9294cc0ab01420aea94bc29103a2084a94ac0430119075e0eb81d90c714a4e31c81d923d54a4603282750dad4a3e0e482128d5301340dd86a8a507162c201527f807e032412b808ca4f3192434d5277830e02d293ac289057546261ca87490e9648a43e791888fbf1f7c3e5526d8ae249ae8ce8660a4cf154c2b752619d8e175292fc60924bb1af43e95255862a19e27aec58b1eb949460ba80dd027148ce03682930169485e14b8210a3ff036c06e8f36a3fb03b491a51fb809649fa8f9c0490051479e2b191df8cb218e28edc5850bb6177404851d98166029c10991d78032015a8eac18901ce04928e8c49523a13b3e0b79283022d24262ea833786a6089419e42c187120cdc72742b98582029415c4907a4121d2a47fc375059e0cf247ac08702d123ae146838c91a7234c1de48e18bda1822469ce3d0a9922be2a8856c912f163c436c7750f1d041e35186948203041c00b8100904f179c34d43f9904e23ac470890910da18ec33f83f911ea1a52426c29307150fe6030806507f223fc2ee8907109a1eac38f8ef887f30fe42ef88d287f321341fc8ecf11a521b60318065069621b444b82c7065e1ce438e88ae87f31eac38f83f891eb1a8447a51d1879e10328e7c56b23971d443d34ecb85be18542b743f980c2019476543f187e2006c1fc51c98d7a18328e2c7ab0e3e460a8e1c3c907e547060ca8548a36b0f742b548e191c21f3436d8906a3630d6c196490b80c2019476c49079216019c0328906a35f021c8d1c14502cd46863528544a333146c34c4f33858a0d841744f2f8c6616042bf804907960fca791c79b0e2d3c2e28d922e91c33c2c27788e09e3b1cdc90492da920f241c78cc5e70bad3c5e0d583b69e230d4c19f4f0f828a1452786c56100513c2e4858f098c82198a783c29307113bfe31e87649dfb0ab43064efb8ac2157c0144ef98552093a773c06700ca175a772c3490d293b760d481a3016922be0308065069e0d44457884d1db30aac1274ed786a60e52769c2c7065d3b460e582389d9f176c48388ff1d9b019c0328ec29d97079c1284ec78f9e1e9a761c5530bb13afe1498339259d3aee00b81f49d730f1c212840a9d6f116422e83c908e93ad602281fa9d631b143ac4eaf830e035471b4ead809613843dc91e702311b76016804b017201cc2fb86dd0d853aae13c839106e13aa631e81fa9d4f1b5c1dd83709d4b00dc0454ea38312039c0a64e9d8bbe11ca74dc0a7014a17fa74cc0731c8a0662749c0cf1d2300f48e0422d84fa07041164e8f817a00c40394e8d829a49a407785129d170aec05984ba9d0700fc0814e81887e016a73dc0a30575169e0c7811e8b4316842d386389cf34cbc0d743d387a60f4431c4e77851a0e747364e75879a0fca1d4c3b107521a52739c491087e12f2738d1cd03064f32737c28d01a60e8415b4e6d81ae0afa733c47d0d9d041602281050f5139961d386948d5f4bcc3574e63831e0a341ce82f50705393e1c4838b0696393a730c28f0575396e06b84ba9caf0a345ae4e51864a05dc09c4e4f859e47aa726c379016938f614681931c79)) (q (ReplayFast.packedGroup 6 0x54e63ca942caa6f18ac10885b8aa6b03e4a7354798ac251e29c1c681270554ce2fa86490d314f7e16293deaa63079c8cf552f89de368aa96c61b0c3e16baa95c21b1e7954a616788ff06ea195c189889b06114bb600c92ecaa4f0e0491955258cae0c4c1844ed7832a3b5a786c5870b020fbc7865523a5e60b82a90d3b3298553e61a594f9089e0514a2685150c6618dc3d6833f0b0a11941f7816500fa4d6aa8fc6350f59547627784f91a6d546e2a982c50c9a543c39387210f2a1ac42669266aa1703e449053cf83da4f3c8c552c38d020d2c0a2950a80fb01f49615519913650d2a8bc1950731545619b869aaa27190c330551183da543e16282daa89b0d2ca26537f87aa4dfaa25c68d289554362778d9ca8ab155c2fa85d2a8a7514ca2a944706960514961550b8a2a188434a5509893202d2a83c347059e0dd419f545380460094a2954fb858a53eaa82d2f305bd540e2468544aa0317d46ec54ff8c8a33f22b3c3d70acd53f62518544a9f7077416d54f9898e052c28a54f783d622baa7ac48d08ad53ce34082cf23cd52a6a548bf6a9e30f3c24a8456a9df00f422254ed81660e2a606cc0d0fd54f3e16293cea9d7123425e54e98caa16e2a73d48f0cc5539622e848d08e9538e058838aa9c3009422e54df869a041aa6ec7a70ea24d7aa6dd3d90b0d5366144823ea9af008c012823f01661172a5ac0af016252d2a6ac1311da5534e012801b020553461f493d2a99f12cc05a54cd832a0e52a65c63b0d421a52a64c29f0731531e0ca8164a98b1e6c3d854c38c9a0d8434d54c181e604c40b354bf827a0592a5ec4a30c0d52ee9018e22a4230d6c0a892111c4552e61eb83c90afd52de0ec81cb0b0152d611f802708b9507e321941f26a1519ea3387e4a96713bc27c8d3ca96313e46a754afa4321a6aa56c3e9266552ae0c480e7029d52a61b08b78a94f035425e54a5a79e1992a51c5bb0aba525a9f8c5bb27e1528636d949f8f66181a9dcc649277152762a99430a93722bc30494998436163aa4bc6550b5d52562f68d1aa9274824170549181f224caa47c5b70f99472e2a991cb26c1523607c891ea917241c1cc5489803607eaa43c61b0d29521607c8988a9070ad413841078c76041aa40c0af036951fe769920325a5472e8e585d88fbf1f7c331547d87fa1632913c5e7244d51ee1ad8cc0a8f3072c2c254778b7216c42df840aa8eb12c42808544a8e70fa42c254718bce1b02a37c04908e951b678c85e728d71e8c3f3869aa8d30fbc0f98584a01b401480886972019519e3e78150a8af19341b09456a8cb17b493c5463830202d2a30c3ef08e93b3e0258ece925303e4494545f8c82467aa2ec289057d516e7638f18a5774aec170545983a20a4411f5457840e5012a21c1cb03f550663d19350a70b1a049c24e9981723a62705c1731c151ae624386b880e702fc03952b38d1e4aca9f6c64927d9501e066805a9d5b05f475653f58c8a50629ccc02f00e54dbe0bc8138a50712249415269817a01d28d7c34b235d08ae13f822a8f8b12043e247c185021f023dcc04f0f710f0623c83c0a37f0634a034331831a0cc2734c02d27e9397e14791be9cbb039c9cc4e5586c248723f0c1930fc11abe06786ae8bef012c2fb4e41819e39023cfc6a10f3d394e031867f00ce397c8f68e5d00ca39549778e5326de39a431686252885054e33f868102a6009493480b108ba062c02a425b8526096a3edc2910fb5511ea23808d28ab006400d9453847251460598456a89f051428b544d828a512e28a863723d5512603180651da5511e05280a70472009c22b5445893e0a5405a54438b1616e41fc544189363ae2a1fc339077150f614f83b8a87707b41285439909e177448054378356152aa1ac2cf061150c60f5856c90cf219ca1885df055220daa18c87128621b6c3d988792867179c304543180ce019478c8878a85f1eac38f824ea85b079c457542b8516085aa14c1e7284f087c45794258f221c1aa11c023002e07ea631c0c718c550860e48214a83f3b1c331541d8c1a49743324e138076384aa0dc0cb011d4dee0e0937aa28345048a785cf21f5506627784c309d1505e32786450c9637caa0ad4151aba17946b054158bda179c6ad54138cb215742d75411a3d609543d6540fa6761822752c0c51d4903fe01c80fea81b159401452278c82489a1e0c3c10891502e1c6838b068e47aa9c8c5992721226e0e8889aa81303343705407892e143c29745fd8bfa27cc0f58a048bfb07940f38a1e8bf717ec05985fca80b17b434d87e50e621e3417386150b1d225e2a888af0bda225aa01c28b04251bfe20e80bd08f613c49cb92650ee212a235cc063009e13640bc86b9272d042e1df847b00623a3c37f86c7021649941ff41b183621df40d75401819e1b829ffc05b00b2029c9fec01b0815489e91386988663143c0a7425b8662096a9fdc1f50b094fe6983871525214fde264863882271384089415f82be1a529fac0b900e94fce92e860680e7092403953f18aba15fa9f7c7d30cc939963a78392875b0eb473253ed8bda163235ac6b50cc94fae2f6836124f148b69168660a7d307b417093e7a5e615c29f2c7df02a14f8e095816f03394ad695a92e0a7c30514167833e838b4c3c96d41c3838a070c35853df8cbe1ac43e553dd8eba49948f2928d000e) (q (ReplayFast.packedGroup 6 0x581e1568b02a473111c91c56058bda5722afac6090f6657d43d85603892e1162b00c2a90c1157fe2468458abfb0aa4a0e55fb8bce562aafcc44708d957de22383d908d957d636d918f2b3157ce4668bd2abe314148e34e35803238d2af7c1032ba9273e0a2834b139d57b6aea95c18086059a473c1450696196cae082cf11ce550aaf5d34d0afd57862f394c2abbb226cae7c2f3067956d642686372b6356dc28c484da3d6213419f55338c9234eaa8fc5e729f30ab4304533585561822797c3ed0b05273e31b88e7898e554400c95b4919b196c46686a32b0a360432d88cd0d4656146be95291ada55c428d8b2b186e26dc16295df03ca03e499a87e2919b239c6c088e7139e53e4a8f834b1ada55c4ac388cd1e5e57849ead3d503693cbeae095dd1e5d547e32d85bb0bce35b4ab8851b165635ec15487b72a6553e64738d7c9a8717946ed48e78cb656144e78d4311ce53e428d91f50b7619c415c85fb2a3e2d4c6ed82a90bca4442a8fc34b23ea239cac285e72b6147d62ed834b2a3e0fa41f7929f23e956c62ed85c1253e2424acec2a922370ab458549098b7617ec15c89092bd618dc2678519223611441f795aa91cf561447395cb1b7247d42f395ee9213179c48486089a87196c1a585db2b0a273c5a78ddf1a1a36d415594f90a36350c9db8c589a8734345a782ab1bbe570416786572aa2573c6a185c12bd6367c2768d4e939f196c0a289cf0d4656146b649cf828a273c6b64d438bc617b46eb85bb041a16c24e7c65b0696176c0a295cb2b0a01ac6da8db9168233fc2f382ab2b6257bc2bf858107ce0774ace89cf2b560cf462583531c21273e0a2806b2b9656c42ed95852bde15fc1f48d432bda13ec4e755ef968233fc15585bb0ce20ae42fd9110abdb01ac0a295cb2b622d0467f82ab2b0a57ac0a285db0282550c2bf83e7099157ae2dd866f057257a62fd912292131ecc3d886db231e1a6434f860f121157861a5958726aa4f5605385308cb7196c5dd865b27aa35faaefc5e70c9a1a629ead5df028a5784a83865b1afa30dc16286472ae2360428d85e727aa1f8c3f292290f9e0b742688662abcf179ca33d46727a957961c5920aabc3578432d8d7eabc7125c22b55e1abbe196cab8851b069605146be8b2b1b0233942f382ab27aa4edc3f58c370e9e0b3c7888392aae30514ab88516a387179c155958a9e5f470c7978518abbf196c6b655ddab9e547c16a82d72699576e14c82108e2306f40098711260d57663458586abaf15742c155d582c6059c063808caba7179c30355d18032009c1f955cfab821eb42c051df8c7a15748ef55b18ac2157cad851f5869657042ed857f0b020f9c8fa95b0a4c3498433054618bb6020ca3055cd8c9a1a6aae5c5db0036020c1f794e4ab930aa4ac5554185525502ae3c2a9049950163269404ab8b193441346b58d6a135aae1c2c50c8e0b9aae0c6350ac25542adac1032b6930a627c8c288cb70d2c32d814529f2561c2ed8531015a113c24d849f2b8214641f383e907de18a43198637098e00a48f5889b296e16e42e455878152561aae0c491089e11b2a7cc5db29f2513a94fc06900de0284056929eab7b01acad955bb8c2e4c42aced4b72b615476ad5833ca8f3076c11a80b49aa354746a8465b8cb60fbc1f48058a7f701ac00f95509aa335442768da08cb756142ed95bd295a1a9c9fd94e500d2020ca3c88ff0cb6176ca7295bb00d2020cace95b0ab7b176c9fd95bcab7f047c18355bd8bb648eca725479a8f208d4ad855bb869618cc31b84c90b0a05043d653fb804e006c2af93faab73155c2f285d4ab6f125c2984bc792b613dc5e355b5869656a419f818502c50e1e19e83b905120e1aad9c33f068201b4ad555b1869656ac01495af82825542ad6c2ab2afd56ae16a82d7005156a60b18167018e06d2ad3c2ab16c55396a728472ab4b0aac1c955a3851208e2ad0c6450c8e310aacfc3c908ad567631e868105aa158431c559b8bce4f529f9d3f31e1156662ab85f5121249e2acbc5bb0cf556561558cf0ab2755bc1a99591a7661a6aac7c375059e4d9aac6c1e505b5547e2bf951f0b0d562e92f8150ab1316d42d8849d0815561e0578193241552b62ed94acab0b18f42ed9382ab07530c1b093b2aadf195c167834b2add56062f3864b0d3555fe1a5871b0e960e4c1cc8353032a0cf40b4822500e2093aabec5db27e155eea49871aaaf30aac1a5871b0e96460c129822500e20cf40b48353032a0e5aabbc71d0e9a0e4aabac0f3032a058a9e2c1ed278a13549ae557383ca543aab8d44d28a6176ca7c556f867e0cf409e814111364d9aa8cc8ff06ea5462ab6c1ed2ac31904ab0556ba4521e02ab4c3c908b531ae320864718d5559e6828b451b7a3144ab2c2ab2ac707b4708556182a21c8e8cf87cd0c2a1c8a9e2c1ed24da4f14aafc6112775557638c87cca91f523c332555ba5e622baaacc5b70fc5555e5a3951118a5555632c85650c71554e44d833caa9b18cc314954caaa347ac19f8293047153fe32094feaa9f19043228d9aaa9b08342dc554ba33a197aaa4c6410c86362a97ed2fd05c1551e167837f067955162fa94550f4a49e2aa1c63b0d020b3c32b8638a8f351e411c554183ca093235dc6bb0cc154fe1678344aa7b0d84708526ba4d64d7aa8bc29f2a2d54eea2a87a52a65) (ReplayFast.packedGroup 6 0x4e9c3b742bd8d421404a3a8ca3030e06a429980b3093e0af4891479780ee50346cd8dcb1692342426182ab2a02352c1ee93610f2e1d443bd84d701e655faa80cb491a120aac350850128ea328c0c381a90a6602cc24f82bd224617946e394798caa417aa06c34b028a23cc19f93f986fe0e0447c532580ee06ac1a588cca63b154c0f682c52c7d417e35085011e1716fc33a4ca38d42140499249db8696051419f837706f223e61a593fb00ee051490280b5089e149ca2748f3ab5e01dc1a58145109a068c46647d5820605a23add0490ce6417a32dcc531946555a0ecc34b00ee1a042f094ca80fb12d425680b480ef4fe403b865b11f2374c6ea864100fa0b0c5ef931d13b501f603b865b1b6605146bc8dd511f2374c1a595af0f5a55448f58019113601f43ad8145069647ac0ec833f06a6190447983811e1651e23adc0770cb636cc5ef8d7911f2374c6ea86411ba2315c3ea875aa7f301dc32d88f92a1a374a47dc07102d101de03b88fb27f236d247dd57511f65034a80555f98a24f3c5a2550583da5414933540da7f201da8c4d55f0ad9368e2b1940c80ef56a403b8b4f03da23ecab08dde80ef154c47d95a9231236e46d188fb028a541cad0855300ee56a26d1d5a911f6368ca80d4dd1b71368e2a988fb2b520d2c0a2833f23d60d4c1128da32a5e462632080769b47368c32095009b472d4c6888da303da19148c455a997c255d6566957517ca1904a90557591f22f8aab5c64b021a395496e84e6aa63089436d962aaa43154ca9847df8c821f7a8ced19d0ad9537632094dcaa03198c3e687cb0db6463c761922f088e146c28b54dd8aa601da8c4d1892aea539a3adc8f906961a040a2961f067e47ac42686212b0e061428b945302ca119c3ad53bba776499a785c663089e1f2ca27918f1e15531e56b8d9315d94c7e1c5829b052e16ca47dc8f90cb6374c47c8de11bba2d445f188fb03da0b3c98f48fb91f623e45f18de11b6e23e45a881ed1bba0514a83931f98b60b1432695811b4123ee47c8db711f2343cad78ddd0aa62f8c5a888fb1bc20d2c0a2931f067e47ac3d6955118b60d4c1c08225113600640ec8d7f00fa51e42278519289e146c24d849f2c625534a8053f98c6e587a9f7c7190e914f7e15482228f4b179caef87a50ba94c7e0f69511058a1934b1787210d62146c2608f0e901b2034254519d8f2a4fba6e7d4dd2c55367613a93f89b27191c9ef49cf8cbe467496749c389fa13bc4e148f9939e23e46ce8d9291f323e432d8db29b3b196c47c89cf2a52315c6e88dd517be19343eac5e7058a196c1a581451baa1f546e88d9d2c36130c31486330c6e0cfc8f5835306f2226c919869b089e1f8ca27934b0936127c2ab85b91b9d273e32d88f9139e36ca71fd31f0f61273e32d88f91a162d2c1a582ab1ba205146ce89cf059e55bc6ea91eb06a6179c32582250d361f8c3f587190e9e093c1cb8071298d273e47c865b18ae273c6ce4d9f86c2179ca9049cf8cb62f7c16284c30ca6051447989cf2b52276c78780f309e2043428d82dd2ad6139a47cd62111f2364e351863b0cb617848f448f99b2636d46c996212a5231641a581451bbe19343ea8be1058a23e46cf961b098618cc31b833f23d60d4c1bc889b2466113ca27851b1c7e126c90e94e90fc658cc6eb56219b2658846da56439bfa1e242905553859e554ca1a563d855a558ea0792ce9b2758f4ab195291b722f4c5a08d93189607b43259641858a56062a984c30d621e3c390926709aa0b7aab1d63d1ada58f4ab1956f06a6560467f55af8696008cad7558197a62d046dc958103da0aac2f395eeaac733fc5a082ab2ac557be2a987e30fce1e4438c86db0d7a499c12985d32bde182aab1cbd318965904ab155819b2656046dc564198960d846dc563f8d621e3c9674ca38ca60b14651563d828a154c31d865b06965884351952923d2587c2f084c10c6618dc3ea93fb067e47ac1a9837906ee089444d80b5089e513c28d849f093653a46a196312c5631746d18be50f261e9a6a1c5e71a854b9e16292e68f270b143298792ac77179cb1856398262058ab1bd2ab259d58d60f58ad6ac6715449a55631ac561e9434f55ef80e20f6422395eeac5f395490cd2192a1d58b6325864d16e156a61a581632b5202bc0c2920aa8d751acb15c5530ba958a62f385d4aaf707b4abd8250ac4f07ac979562583da0944b0ed61d259d588e2f385e517e54a4e34092932aa158864e7961ea8a70514a298516ac3f05141a58f0f0a32561cadb561d8e3e1e62b0dc14506961464787844f2b0e14c2b0cc46702c94bcea8792f3259d585e162961583da584e9dd92cea6fb4df43065611a84a088ab07c2ab230e57ceb068392a853081ca1455ef894611baadac0cd02d155e648382dcaae336f45a285710ea255e2a67c5570ca217949c3c2070b1d12ae25594cea3eb03e40f6856e9d0707ac16293bc92131a04aa891eb0046009c26481d691cf006401195ee919b058c741816490d70a649c3465babe60514466834b0cb62f84566886b2ae2239c5f2851b2b0a47d42f386a3055224229aac5e72295239e1a581452ae2561c9aa88e72b694d56ab8865b0d020d2c08386a3028a561c29880ad0166029c24b920b26aa14641cf86290cee19e42e08504ac1b1af43a6560b89f62eaab04c2ad2839))))) (q (q (q (ReplayFast.packedGroup 6 0x585492d84ed17a22dc4a178b94a4cf119ca0692672a0213b427d89c0a87b13b427d8956a4cf2ea42768bc488cf01dc350834b0c7612c48bb8ca328ea18ac32a81a30a36119ca0681590a6602cc24b838b08de0cf41ec8225287a07b4933878f0f321e6c38f962b049a0aac2f385e51a3d50f62a98b730f4a2f729e7d3cf139213b44d753e7a7ce24fc276893aa7cf13ec2788b18a79f13ec2788d3ca64b26c427689caa4ab2cf4278894a9b33366427889d6a45f4f9c16d51c5a9de014a588c225162141d60a285189f4b44348a186052295364e3248daa8fab31a46908df506c21f52588c4470bb1276e05280a307151f565b18bf518d25594690446780ee0d2c340884d2b0e068c233469f8b9616ba18cc5530ba5093e8e28dcc81f703ec1c3831900ee03ec35281ab049e0d2c34087d50c6e188c34a85e11f4a1a7a3eac2bd0d3d0e1e167838686331a0403b80fb0d4a0d2c3ea86230d2a0b3c31b81ab049e17847d283191b251f5607d82bd00ee1a940d5824f0696364c15e838700ee0c6635281ab06962c449e7831917b90e1ead780770d4a06ac1a588ff06ea0ee41448239070e00643ea42bd828a276c15e4d9386322d22588cc55063351c43c98353287903ee1278319059e2c4434f862301f52c4618c82cf0586093c58890752c2a154c57186471b26133493550758aa62dcc323918b24d61f34266934a96230c64311824f01f70d2c34080fb1621348e086904e9623178483a869481f7197407d46c1851a0e2a34fd55f17b10c6618c824f06961b04588834b0d3e19943e68b490db6179ca3883372c551a7e2a9869f05561e4c5ee4b1197b24f145a2469f83da467218cc34b00ee093c0a2833f06a647ac112955700e2554411a95af27f62c4434f83191e121f2c8c7922f0a36513ca29844f1dba233218ccb65063236c432286ba8d3f0d2c0a291eb2aa208d419f83530aa651c434f8b33167e23e42618381298d1a7e1a5814523d6089415596250d3e2f0a588d255173e348c588943b2aba3c2292ad4711746589458a52518c8233ba900c36107251b066848d050bce1b0478483530f9a54c419e47938bce497c78444678f26059218cc2ab1a45093e12784670c460d2c34083190bc21a546ba907580ee1a9416786370696051478785190a52149c29e806f08ae0594af2801b014a02323c9c69508d6152a18cc2cf0c460b0c31b807706961a0418c81ab0d4a1a543c98fa51b9237346cb8b471b3207b4ac04fa586960514b0c8518979f0b5c1a587c3828a23323c9c6a517ea2f3c5bd85530986194c35887c30f1e1e149b08bb3096250dc4b1851b24010c6616782c30ef203ec32d85531b9103ee16782d70c6e01dc1a58321028a3c3c28c852900de114409295ab0632233401580830a6e14ec7d29143209e41d493480fb24a11de65d08bf5179e2dec5fc85530bce130c32595708cb73664261865a88cf076403b82d708ce1e4c0d59325194605143bc479388ce0b3c3c99561163734146e58c5106c2559a3c9c2cf0c6e2e7c5e68bf716f22f642618f0f0a3655ac4b0446780ee0b3c16b82c308ce06ac9928ca3028a2c6a233c077059e0b0c2338792a2ef1a8428092548f27154caba91772a0a2cd45718b091692130c3c9550183da352ca8d8c26a2ef45dca80557597ba45dcaba525b976a2db4a178b909637154cabb8b3515c6496c58d5577aaea54160f692f3184e25bc1ee80f92a0955d62a98bc516e62ea492dc4c30ca6496c9b047938f26179c3f294c2aae34a6ca61547d8bca51f2ab0c07708cf1a841a5868129960b3c3158637028a3c3c28c846702ca14dc92a549f8f22527aaabd5af069655440b38019020554a628d8546a63b19341b0931ca9fb340c2f296009b87370c682542f85560d849db960f0a3653f2997c5e703d658f28fac5e72c79314e2f388e783ce58f215ec34b11ce5542127c24f03b235d46c6834b028a47ac112833f06a6514c28d963b1b21093e15e824e8f2f0d2c09e9586849f093c4ed8dc9049e276c6e689db00ee1a940d5834b168e366432585e717b607b4ac082c518a623fc1ba8225077258ac14f932e849f1e5c6908dc92b4e2d8c03b834b028a0cfcaa891eb06a608d411288f9034605940389577049d1e5e3cb91f5238b0d2c6838b471b320aac32585e717b607b4af7869b06a60cf411291c52c554c762f382ab2b2147d63cb80770696051419f91eb06a6089414988f90a520e04a2784471d861e8c3f388271b2f192c3268c468f2f2d9c69282ab1b9a1a7e03b834b028a0cfc8f58225052623e429481a3289e05942238071285e3b0a15ec077057a06aca9489db19461a7c3bccd4713aa2d148fa8bd88d3f1de40d58ca30d420d2c2f3879707ba4d846e7878f0f2208948c787b3067a181c1a984a30d3e146ca1b4797984e34d458d864d175207b4b20477998aa366c5a4865309864c745ee42bd80ee50343cb95571b2e2d1468284c3057a351c1ee8dc301e6135c3bc87952659370e5a2957103da2f6215ec2bd0bda51e46e155578f2e503403b834b22ee179caab83dd26c2373c3c78791044a463c3d9833d0c120d4c34d864b2b2a2cd2aabccd51a6a2c6c32582ab2b06564c613517ba7621a6a8bbc5e7057b1a84a3a8ca3030e14cc24d849f092e11dc2588501082a0af48bb917b22de030c1e184a90892) (ReplayFast.packedGroup 6 0xd4c3d993409dcf464c773958aa557209c773c3532c9d3a9e0bf847d1d4d1f461be83b28907519495588ae813f179c320855702a2464ca33958b0f9a1f4c0bf82a3055e1b6c3d08ee726a21634241809e838f0c8c0e387d1260d59462a987950f4659442b655718bce55c41dc829f2b155286a5085d2aceb012484c56738d42140433a47dd8c9a1f72b38c58b22794836326920d2439482e1a5833f0c460d0403693830bbe482a943c18100d60354943566f890e4e5ab36c47b09ba4e5a71bc0d1032638dab35c0cd0a9959a603682910169599e24083c307fd0e6e1d2839b0d2938060be8e00acb7596c3a45665a1b20b948965663828a18dc19f5661a262162c894565f828a59761a5833eacb74bd4b2cc2c70655497692e8660acaf530c82f91f8acab0b1c35856538f221b6c4579651ac5607741128268ac9f0a7c1da549b8aa21f8c3f287e70f221e3435e949a912f192444b4073805a01caad4c0871d3950de3529436a8d3177ca34539981764e62789c5dd2b51027633f8f13013a47b402a410b8096042a93dc04b24f54f7602593dcac9b00ec910548ba9164b6ab25c2b5056602d2b24c0471ce9591e01c8056ac8b011c1f9563f81aa4abab1dc23106810e5e1558396aaf355e4a98563384e209bc159823e84ab23fc1ba82550771520e03d9482ac6300f402c5625a21a42c410d90d8ac430d6cac8561f80d201bc239561b80d601bc28c55bd8c5218ac0784e4f869601ac03680a90156393cade5619818a0232b0bc35b1701364e3208d92abdf16a431c55e5869e06ac0b455af86b6259aad6c6590b6930a66148c5a88b7116c02a55a98ac207c42c055a781ca059aa5bd4b7047d52060529480ab43060491a559582d20594ac9c0e10d95555eaab8d24a82f00a40a095b29213505c4845587830a2132a57c35b295e4b4a126c227049947068e08394a1f713bc27c8cd2a16b42d47d3824721f54da69b485d483d307a4969552783ca549aac1c2431c4555fe34b90a8aacf0d6ca9350f58d1a05a284bc35b2b493e1e8798f87212d426603795669f37064c19f4f919ef643d47cd824721493dee7bd824304923e427bdcf7b048a426256cc36106b62b624e0c14313814c1634a930502c955de2988516aaeb089c194557186a6464aab7c0490afd55ae1538222a4d300c4934555d831648d275dc0231d75387e0b2816900d655740708e1f008e0154ab3c3c90051558622d855f07921612aafc293047d557601380230cfe48d442480b12ab34e4c02a45a7861a169c18447258e4a0b6a6c9d4171b254fee9fd8b66aaaf333c1aa8c6caa630d6c1ca5527ab4a241c9694f33898e050c79995e30a313cce289851508ae050c8f147ddaa1e1f74799551b827e1452a82c2271b3154063149588a9fb556434d51b78cb24f9c31c44cba36e132aa77c35b17f5531e0f2821ca8a70794969544f861a50be0758638a81b02940518388a7f737d41138ccea7cf0b441698028a79f0a6410944cb98fe0d9c60f446b88d6132a6a9cd531bc14e16043847097ff0d6c1b08bfe9aa713e46a9532589f23212933c35b0651496e1aa898c85b30b641e65219808e040a8dbc36106b6302a8bbc13f0a31417e39887e49b87195c6e14eb781c6039431c4e4d862a19da6cbc6411b2d384605380b10369370e16983089b334b4c1ad94ba979f4864a614b3b855a4eda58dc35b28c9272603d81649383131c28a49938b6e1eca484c6431b5923e61ad919291e70d5470847d596d60d9c5bf44b586ee3932235c4ef09fa264a15ec4ef09fa2702127c0fb049e01dc27586a5035615243cb854d095a12d41a58533028a0af40b28623010611ac9c244618556461c1cc84a3032a1532127c0fb09d61184479824f168a1f5449f8dc8849f03ec23084eb11e6093c27784cf1b35093e07d846109d623cc16788f9049e13ac47982cf00ee0d2c31d86a10cae55bc484835307024f9c2588ca328ea06540ac8533092e11bc1ec935f0f321d3c1ca8b0891f3118407d87d511f124fe27784fd139123e627582cf049e23ce167807706960514479920523d60cfc256952691e70d2c0a291eb2aa22c6c11a88f88fab03ec230834b059e4fec03b86a12ade0e041bf87d509d601f42a681a900b51f561a58461059e01dc340940d0c76195c48486a12ade0e04ad784b1194651d482f815702b214cc24b846f07b20f8c26486390a9e15ac3c887510f66370cad694fc8ef34c9427d84f11a7d132e67d84f1133d11362388eb7089a4772230c461099603ea267c641099e49aa265c4cb0cb713bc27e893e899713bc27e89c912ae585c4b6446789f213bc58c446181f6119c3ea855308c22d9c5898ad515d60d84162864d104e1f8c265934a88c313ac03b834b0d02196c230868b0d122cec8db88f30c6e3c3a230c65b06961a043bc940d0c6e188c83a84610d29196e3ea85530cb62f6a59dc0770696051458d884d0c6e3c3c29e8bce963701dc1a595870346151a3bcc4eb00ee15143cb8d990faa0d2c0a2884d05861de40f684cf27751e96260934a88cf119c07d87a516762c6c2768b228f4b496c9f380770d420d2c8bb8ca328ea18ac0d1851b0a6602cc1c5833d044a154c5a487a515c5496e03b88f30c5645dc9f3446781f6119c9e78b1b80ee45dc315940d16362f62233c0770d4213ac23392670586)) (q (ReplayFast.packedGroup 6 0x19413f928ca75709dc13e8f4127563cfa8f9c3cd23e54e5ea04952b272e3d02a95d52b1ea23a4c7a380cf018211e4a0080531e9e005cb45877124ca59b49938f34aa57030423c84a90ee24994b3384d928023d3a9cbc4790182013c03396bf2a563d440b986cf0eda4e5abacc6011ea954aea95816f02da3cd472e8f36aa575afc027806708f20304367876d2a56030423c968b1e9d5d5e21e9630aa57110c7198f3b2a565d5c7a4552b9c72167ca95575788f21db49298f47082e12a2b5fc27304ea09dc13d8f3f1e7a5afc7aa5409882e3d1c01e841500b14e5e23d84a89f6f0e747a14e718816029c02b4e57890e3edc7a84b5d84363cea3afc5971eaa0a642cd8213003247322cbc5e30b2e3cd43af97571e811d7e7498f47091239c4a048f4f272e1d7c35b81371e76395c1458b5c9caf3cf4142858b037608247a182e50756395c7a25757819a016c22097508b2f03342cb97559e9a110402d45979eaa03340c197531e82473400a859701662d765ae83ab1e85165e78a93a51e7a165c79f57538c0a3d52ba8c6051e9939c6ba88e711e695d4626e84e11e9e3d4422185370a095d3e17c8f42a5db4bb402b450d892e1432ba6c2f31e855d2e10d8f531e7618143b48f4c9f6f120423d8f4b1e9a01bc71b445f88be3d1a381c34b02d11abe0b581228b2f3d4cb9784151d263d1c21984411e923edc2c583bf0e063a4c7a380cf00ca0a14026858b0f8212241df82e30e6a3ce47a186af1e8a016c20a844108025c547a645938b2e164aba4c35100f605a2a3dd5a5120e5632664d47b1a2d306e60d8cc906aa319aba3cc611a320d546614c19ae8e30641b38c78ae8f0d841ad8c04980f306c1b0835b180d56be56c8adb15de0d9c58a4ad995b22bb41aa8b00a4b7555c92d89a0aaaf56bc4bc44cb8996555a60bcc1706ce31dab9dc3492e75495692a8b50ae8b245c07c89f2ae873a542688e1aae8318f4448411782de137408b573d8c765cf2b9fc63b063e3832b9ec31f1dc1003e8fd93dd001e0ffab9dc34303160cf2496c92d01f22882ad7d5af12d15ce6a488a26ae6f0d6c1b08c028a5f14bcabb80b4ae6b084c188564781a2591aa77c36129dd32a66548c4906aa33f2a99c64b2a650cce199940cae670d3c0805731819e0172b97c0cf00b507f61fa802703f95cb600c802707e9208e2778822a30b0aac8c25349a6923952b95c021003a1322abbc0ad015201bc0359576ae5301a4036868b0d1a09bab93c247048a3f8ab92c5df23515c8e31586350b5d5c861139184aaf30b1cabc571f8c7a5c762ee877cae37176c94f83e92c3d5c66036806b059e0d0ab8bd26508015c563b093b0ae2702b40548530ae2301b4035834906814d1e1a383408f731ee49a3936eae1f0afc1334f0d8bb63c32b86c5e72b915c2e2ed857eadc31574b70570984de4e9413856b5804a131428c96b50a2553b635385310cae53b2aa5d54b26bd5c1e23a847107b2111c8e7570586925c14119951cae0b00a40a595b2ae07113c2938512a87f0d24a1f826cae03177c159964b00fa113c238408b84de0324045517b86b645eca9856ff9e2a16c2b7ec0db02294ade32392b6adf72f7c0f38accadf307ac0f28b4aadef185416d56f58c7a18ec2e556f39dd21bfc77156bd828a541a231c46301965af23abc1ab0a911d4e3ab8752ade3258c0f689e2addf03e451249e993d203e45f856ed8cb20c42b75c2c7044e0cbab1bd637104d5ba60f5931aa70f19449c354b9a972115ab73d0dd20a20b9489752618aae179493056e5a5ca531ab71c7750e415876b0e824caca30a7cb2856e1ad4216e2b6fc1e7259d14361ea850d08b9513e184830d031e513c08f56dd84660d0ab6dc1eb0e455b662ee85809f3706347cd506782ea05e483356d78d260592b0cc0372c312bee57d81eb15815b56aac83c900a95b4e9b084f92a955b461b382cd06515b3e3238660ad9b127c8f756cb8bb6161ab64c5ed0c9212fab1fc06d052a58fa60dcd1f18f60d9c60d521783920c0c90b53b182e2030436c52d7852a08fa8c2d18506aa4b5a9a4d3b126915b1e2a280d50a915b1600d8056ad8707940f38beaa4bb49743064e459c8a2ddc0f28ae69c8b07ac0f38abe833f02e47348e45033d5b061a78164a45713cc322865f24565632b5fc1d10b36084a449c1d711255af624684baad770a0c36756b9888e144a195c2cd06555ade9d288ff06355ad60c6814cad67064409156b180ca018c7b44fb788fe12247db42d9804e009416c53b582de4ed408856af824e3d0ab56d23f0a993a060688e80ad5700ec0fd81f52d5317742bf56a7819a060c0da56a58d4215320ccc0c103315a8e2ae85bb0b015a860e8829104215a7e922969d80765a6e0528052ad331954b4bc217015e048ab4ac03902055a4e06681b4ad23048c09080a3002e015ab47c495079e104a9d9d465055a4ecab46c28f26f246e2b45c41b09515a26b3b85190a2a160cb43c3c92bc55a16025804d05d55a0e14c8216ad0303e49d655038a4e540c289567f868e145428c8497079212d4ad9567d853e1832391c7232313183c8c447238e4619820fec04903f959ee10681f4acf3190c2fa8698acef18cc28a851907ae578a94dd29b0d39495627e89428f0f196c92a45218a4204d493e8786ac9f179ca4f92cea68317b445784830f22) (q (ReplayFast.packedGroup 6 0x173ebae8025002e39c22d0c0a70815164e15b8f35003a003471e80d71e8a3c541728f3c845308a49bd42f58516008c72f422b8dde0eec38a81c105ca08ac15388ca856f0adc00b969a856f007400682b7016a16847a291b31e7a164c7aa974b1e823d0c17a839d13b5164e15b8f5301d603a46fc8df70b26180215bc5a11e8a46cc79e804d01ce3cdc03180e90506036405384770d5e173c376974b1e823d0c731839d06860ada376cf55093e3d440bc92708d5f16847a291b31e7a4ff43898f4d1eaa5d2c7a08e771e85173e2d08f450b9e3d0c17a86ae8b9f11dc05385a11e8a46cc79e804d01ce3cdc03182831bfa1bb42e78f552e963d047db82be8b9f0364011849f1ea24a149b745a181ce3cdc07480d900460d4c2e785a10dda4abc24f8f5126de0c9470b52af8b9e03ac0748df91bee4abc2c98f52a55f18042e745a18b9e1c4c0738f3702ee46cc79e804d00c603ac07482831bf237dc6fe92af08f611e47a48f4b0b425a3a957c5cf01ce3cdc0bb8063050646cc79e804d0e2637f400e800d08ee1d9e05a80d11e991c4e00e800d016e4ff405a84931e99173e0738f3702ee0d4c07480d9003a008c0068f550b9e02dc9fe80b51e9a123c2468f491e961c4c3b387c51c2f4abc79f47138dda04d22e7cf5501ce3cdc0bb835323663cf4026806301d20a0c06c8023255e3cfc0e083250e2608bc2e78f4b1c2e4c869908dfc9c2f009400e800d08ee11fc24484571e9a3d242558e168e27036438993218dda04e2957c23f273608e28d9d74f236516b62d285ad0c714a16190823ea507008c10951b380460842141c28304e6008c108828325063d5414391b2a5070a0c13980232ebe084a93dc5a32bdd1bc69cd889b06890a0e139801d001a3cf413b8f412cda3cf413e8f3f04e6008c11f82851eaa12647a5849f1ea249ec7a6827d1e7e09dc7a082831e8a036419083391e6e4dbc378815507823d1c7498f52a4f70a147aa800d09264eaa46ec2d12a9a555235cc00d023d14960b98f4908f61ae47a984431e9e17b429246b982e6065428d8f4908f6128c7a984431e9e151c26c85250be6237435c52599e8e3d241df847b009e01bc20a93fd001a125c92c8f550b2e3ce4067966d1e2a4e941468f3d1e7e3d142c581712e2e54aa92cc497001a47fe147966c8b331664b474e41893a0034147966d002a39047a9430f8b123d4c221830ea29b0a6c06793209cd7110406b805a9c170a3c957475dae963d0235cd3fd009e165c7498f391e8e05cc20b9284880b4f741ff419d81a2016a089c6b726f5003692c8f4d001a11e47a581131e9206747a784310f7d06762028f3d24b23d34006847d1ea2064c7a281911e6a0b940c38f39031a47fc9fe812b1cd64ed2006d2591e9a4ff42cb8f39001a3d140c7818b03263cd48ff8f51033a5d4c7058f4e833b044c7a484051e7a028c0958f4f08620c9cb978f3b04363d02006d2591e9a4ff494197590b2e3ce40898f49080a3cf4026816b0162028c1418dfd0df2003479a8e6b033a1d7435c4e6b814602bc1c78391057e3d0235cc1910d723d42006c4051e7a013492c8f4d27fa5d640b58283251a39ac0898f4905ca0824006914d24f604ac7a75759a4b23d349fe81131e92101479e80b100ce018c04c8f4b1e6e0f3c0c4818b031a3cd47a28f510012136c20584311e9d4ff606091e4a50716240898f492eba044c7a480b10821044e08993fc9c8f105c7234113a4b23d3423d81131e6a062479b806302d6101479e804d03063ce4060818f1e8a0a0c946926503223d4405880af082a5d547a784d908064a0c2c49758aeab110c7a9411382263d3cba9c0a30dc23d4a089d1e524b23d3420d847b0182044c372966f8e8a12a292cd66f1ea5044e09584051e7a045c0899258acdf11049fec0a300b54a460eb823ea4b30b947a2524f817e47962cb8f38822705ac0c7818b03263cd48ff81131ea146ceba68f44a29b02c4051875d88624ff402b4405880a3cd405180af00a60064ba78210880b10143ae47898dca1d84201475d815e496410844058f1216242cb8f3901463d4c2cd859f1eaa3d24202812b00b6110c7a7440581463a447a382e30b2e3ce4baa8489077e030420b840508023d143ae818b032647948ff8e011ea11e2605180af249e084a35ccf4f014602bc2cb8f3900a604ac00c8f351e861ae479e82f904211ae67a785971e7204ac79a81891e6e028c14186b91ea5149626c966f0a4a1e243ae46b99d223d1c02d843308823d247a680c10d713b3e2708402880b05ac1438489080a13847a8818d1e6e47fc031927a880b4f74767806500163cfc2028589252d397e17182108f17063c092429d81a60a723afc3010c720f3407584c88de70f0c20045f9885a5b148d945979ea61bcc7a4875f1e7a165c7aa88850bf23cea379c433280d17e610d8f431cbe3d0222fc589229a3d341488f3f00ca0a2c7a082991eaa012c13980b3014a4a44a9586cf0f16499437997530bf2173c7a98f4b0b3e3d242018405082a0efc22f84baaea702cc05786971ea214c429d85351e723d3c1c8812b033945361458f4105325d4a004c17b00960b94003928d258e39ac0068208800f001c004914caebf166c7a9542f81d250babaec4331ea55d6e00a806f01423d2c7a9805708823d3421993971e9159b606780b4aa57) (ReplayFast.packedGroup 6 0xa6e14d90f7048e429a14dc249048a426a12bc0c11ccd0326064825724e90a0e232929484d70294108422b839247ca0ead6a10a5a09ba0bdc5690b8904e60ea8212800f001c7a940f181a217e2003c22b1eaa001c7a48095886600369c8801b00b1001e1158f5502f63d04b5f817d1e9a4ff42cb8f39012a3cd40b7804b08f604647a78443000e5abcb188e331e8e3cec006928d24ca0c3c089400d80ca3cfc10d8f3d0b364a5a003c17d1e9a165c79c93971e96025479a8007001a04e42708f5101e2018c79b83310a1e1c0c91a40f18b2e3ce404a8f3502fa3d349fe817b1e825afc08c8f4f088611ec0b7804b251a49940788e3316ba3cf209cc5971e72025479a817d1e9a4ff40bd8f412d7e04647a7844308f605bc1358139001d09ae0bd8f412d7e025479a817d1e9a11ec2cb8f3902de4ff408c8f4f0886002c2028139882e04e208cc47b02de04ac20d84dd0232002c007422b82f63d040be9750823304ac20d8118838710cc2cf91d9082105ee2cb8f392eb605ec0e18f5482f705f47a685971e720034720817b1e924e5c7a541c3ae5e3a4c7a3817d1e9a165c79c84331e9214949cb8f5124b23d2a0bec441033905ee24c91fe823305bc26e8404822711ec20b826a81e311ec02d925300b202947a38019082e0efc10985890801025600386b88013035c7054007804a173c7a480f11e6e001c23b8487090211ec7a88f4b1e9a143c22a91bf09620672003d1e5001202547aa81c3000e3d440be822b056e3cd414180d9002e05bc1924095802e02548f88f40812b0bd4ba58f3c801308ac17a8f3d0b9e3d2415b8f35050602540bd8f550b1600247a2828d0eb90256059822b05ea3cf40038f510b9e3d2415b8f3501b202549fe924f1e9a3d042c9828f051204647aa8f3f0dc6162c089417b84560bd479e82b71e6a0a0c06c829b052a3d1479f817b05ca4f0a115c5cf1e920adc79a84dd1e9e005c11542f5800e3d4417a82911e7e0a647aa806505060a2c7a0924f056e3cd402582971e8a05ec36c8155070602cc0068532870703c479b85cf1e92143c3e28f4a85eb03c479b80ef004a005c00e80231bf237dc1088213236e16547a94209893e1b420bec01d001a02dc9fe80b509223d32003c023000e3cf410482971cbe001c79e8209052e0adc79a817d0b9e3d2427080f11e6e0a0c06c82f5258e019479f833928b10bd601183828413001c79e80231e8a082417a924f1e820a2c1c1c8cb0b12084a17acf450b9e3d2406c82b71e6a08247009281000e3cf40be84e100960a0c963952b1e7e0a440e18f5504531a5c4724209800e3cf417a8f41249e0b8c15b8f3502fa173c7a484e10046085422f8210800f0adc79a800705ca138c7a2400784123d042e78f4907063d542c58229056e3cd40be84e1050603644658007258d138e1048f410b9e3d241c18f550b1608a400682e30c023d0a114c5cf1e920adc79a80d905120a3479f8f4505ca08a4700438384123d0415b8f3502fa173c7a484e101e23cdc14180d9001a0a3c38981c3258e138c17182e51e723d141d080d3070605040d741c381e23cdc012802300ca019c79f81c31e95138e1048f41051e1c4c15b8f3502fa173c7a484e1050603648fd92c72d5e0b948a68f4484130adc79a817d0b9e3d24270828301b2005c92785971e725d2c7aa8209064b47ec0958f4f04575d5402c42098046019479f92d701e23cdc2e78f49056e3cd406c832106723d141728e010da63aaa0e1c499047e052c22e4139ac623d1a078c2091e8a03c47a081c30b9e3d2472b82091e8a03c47a081c3001a493c15b8f3502ea018c025828301b24c4c93e822b05c60e3419081388457018c3778f3d056e3cd40ba80f11e82493c10d8f3b0b9e3d2414180d9258e13747a78e331ea5082607882091e8103c60788f55003a003414787132cda03c47aa82b71e6a05d403185cf1e92012c14184770932127c24986d91e963d447a6876107861384a0483fe8413070c9278023041216b437692851e7d08262e78f49003a003423b847b0ecd070e0788f550dde3cf415b8f3502ea036414d82951e8a3cfc192822b027103c63778f3d0eba03c42e78f490dde3cf415b8f3502ea0364144828d1e7e3d1419282e50f821abc37e40f18b9e3d243778f3d0b160adc79a80d9003a003407881c3016e4ff492788cb016a3d347a082e5092212347a28f431ea23d2c1ce8cc50f71070e3778f3d0eba0adc79a86ef1e7a070c7a182e51e8a03c400686008387173c7a48489056e3cd40ba828300c6012c36c87610dae1adc3778f3d0b160824ba5801103763d042008f3b082a1daa078c5cf1e9212243778f3d0b160adc0988f3502ea018c025828301b20b8c16980f10982232c36b92c70d6e138cba582090376070c38282229197173c7a482b71e6a036400e800d016e4ff405a8f4d092212347a88ead1e951bbe01186ef1196493ca018f409197232c70b8291052e3cfc2d68f449c2f1bbc94148cb8b9e3d2400e800d08ee122423d8f551e9a0a6406880b48ddf008c37782972e9a0842377cf530dde4ff49278f4d1cd63d02377cf451ea6166c7aa85cf1e9212242d68f3f0dda0c84a2c46ed856e3cd4031817501b20a0c02593208d5f49f409c45ad856e3cd4031817501b20a0c025931324fa3942076c0ed01de16b2300c39d0715)))) (q (q (ReplayFast.packedGroup 6 0x1a840af851b17ee1e0c5f7947903de128c248841f16f213945cf84e7053e0aa41cb8ad3032614ac1c680a505264d3c25d452b97ee057c28d841f16f215545fa81ef094613945cf84e705522b4c31d8e010bbe2efa273c55517ea1e0c5f794790caa057c28d8bf703de128c35085350cea16ec20f8b7909ca2e7c5f484910a6e18ec30687b50f621c248c78223243a079c1a9836715a60adc5c58ee501ae167a272ce55055a47243f3441f8f062fbc2aa8bf50caa1a840af81ef0a6a19d42dd8be90922128ca3c8bf70c76488c5cf82ad0c1a1ed43dd87090e9e088c98081e717162b4c77280d10b3d07be2aa8bf50f062fbca3c8bb10a6e1a84b5284eb12c22f3429584e5083e139c5bc81ef1dfa2e7a0f7c34f062607ba273c10d209a19cc83244e597ee15545fa8bcd0c961e0c5f794790a6e1a840af851b09ca1e143f4869d06a6139c5cf972f056d139e1a985f317ed13962aa8bf50f062fbca3c8bb1177e2fdc5e6864b0986258427586a10c76057c28d84e509ce0fec20b810d16f23d1434c869d0bc60d4ca518be91e8e2e7c1ad8b8b2706177c1274f47862617e27a2c55517ea25845e6810d16f2130c275878317de14dc3f187eb0f221ddc3a784d701e6049c47a8ad326064cb45cf8f3f17d11e0e5fb85370aaa2fd40af851b27721f943c18f4509465a942758501179a48945d84f4582be146cb648bf68a6f15545fa81ab173e14dc32b865517ee52a49d98bee8a6f06a402d8bcd0aaa2fd4350815f0a6e19d428d94790b822fbc5f4864f17ee3d0e2f6949b27711e0616692bc8a57057c0c88a23023e009407480e701be14ac07587808a5719fc34391dd02c614ac02a4781979a1e043258bf68f03057c0c88bcd0f023d0c091855517ea057c0c886a10cae047c33a80170b8201627a1c4c30212057c28d84eb2d66139c8ef878517de1fa49dc8bf68f03057c0c8812317d22f342aa8bf502be064426181090c76146c32b8961023e18e427892070a9e139ca3c878117621e448da48d38d4a0d3c46985f88aab15545fb4bd9a4be1982439c0f32c7115560af851b27ca0d4c2aa8b9f0be752a41ad8b8b059e288cb2f8bd88aab05443e9815f0a364f942f9870b06a621cc352855514462f641a782b70a4e14a4b258bd90cfe2efc77f8ad317d2079c11145f386a60ab45cf86a5072e15560d58a2282bf17cc0af868d0d4a2e7c15686a117ee2fd432086610fae1d3c9808b8b0aaa2de41678353067e1f4c3858a23028204f418f95bf10e3080411045f382be1a945cf82ad0d422fd45fb86410d7515560af86a5173e0ab43508bf517ee190433085550fad057e0af8bf70be613ac4388bf51e121f4c35e860d053e3d145cf95fd15a60d345df85df144606ac7a14f4590e22fd40af85f309d658227a1c0871e83565413848718be613ac0af8bf710e22efc5cf863b1e82288c1ad8b8b270656142ef80fb17d13d067a185df1e813d0e51192f90c7646a47a0d60f15a5107e5df87b50ec6108420f83d907ba0ff45f4957d17dd21c62f98501177e4ddc02d45f38be62e7c3ab8a228be7057c2f9486f8bda38fa2f9c549032a0ab49be45558e9e48021cbc29f05520ee41a68ad283df59f41de41e38bbe3b920afc4a302be15120dbc551270d057e4b08bbf179a288c2618bf70c96128c2a5819509d621bc43881ab173e3d045fa85011762129425381b715a6057c2ed8be907ba093c5c5835b072e1c0c3a487470be61e443bb918f0ae215ac26b869d03de078c2aa80f50a3e49ba0afc4a30a9606ac5cf863b17ee192c0ca938317160d6c1cb87490e8e2f643c8918f0cfe2c6c34d815f17de178c23884750f7e0f64a51932d17d106de0db93d29e8346343eb874f2a624c0c5c58ad30bbe4b0c5ec4d2389ee348a79fc5bb266d3cf60f693bc9e77179c2f68dee9e7337cc2f28df493cf17b44f34f378bb611441f384729e6b124c25e47c185521f02797c34b028a57524e6c4fd13993c5e2f3949f26bd38fe71f8606934b13e427e84ef13493c5631d86a323d10b7e16382de9d5b0d2c0a295509d57548c4574e7783d64bf2186c30b061a0a5c09c4e71855a443a735c2cd2695399e0f68e658f2248a4731d6f70ad9397e98c8f089caf04b40cc4e51858e48ba720c59b2d0538f61f496ca9c2f01c41228f869c170f4c20540c788f61f22047c0c7011d380635291e89bf3179cb154df786aa0d9c66f403f82ca00fc0b14da1808a01040b34cc5844e56e2609c5d5255a0ca25aec3d3081d27765ff8c12938714a4a8d46e98c36189437448cb804e08f23e2c03b00b11f062f6940f28591ee62ae85bd1e5d1dae1a881628ecf12c49e9475d869209a2389d5f30c111c1644d96ec8e070aac1cb960d0c111bbe07c8a1c8ddb03e450d46b989fa1ae2371c06f05325422369c06f092e49da14dc29b1f3a3df41218f948d9f1a2c34983b48d7313c46d046b7896211d2357c9c313b918063148637061517e6352834f1e2d173e32b85ad9cba0c2a2cfc5df0975165e125874105b516562ee858488ab0d2c22a45938bce52f2292c36102a21f5c1568e6489c70f6422395a888ef089cb6844559e1e115483a445f858a5a043e6918c88ab3e6cadb44018bbe01da1c1c5df27090cc631a862706110c9623e817f0d9d0c3e232956885eb555c92d836106ce25ea15bc34f0771) (q (ReplayFast.packedGroup 6 0x49d40ba80670de6030c13a902f24ca4a340b5938120cd045601d81c9042207e408a4211826e09ec20a842901b6045c108910f0c0a453a108d4210b1207241088273249211ec027888524ee40cc831905d00ce5c54379427b839200ec9e382fb042202cc0fd83c904f50bee1e481c9007607e410980b303f609ee1f48456822f418493b913c81b75a7c088843b085248fc20a803b2e82072417180db204645e48b58f2102521374b7e81fb0dca0f942be83e90ec2599c8b9806f21323d3c938941328a2084a06dc1c90076036c08ad69b0425036e08b843b082a1624107827b08f6036c372876106023b3c20184dd212245fc06686d281b70b8c08b8111087622147ef909101b604a426e811484f7045c2148885211905d61f2806b269a03bc8db4117822210ec214923f082a00ecba0816f02ea09ec17182fb25de4a5c2c481f90b46045c2fb86e525021d8437b83031cae45b2181c58900da11ec1808ecf08060f2426e91b70a1a45fa08bd025204211ec08b84dd0f110bee09b8e13247e10a421d817504f65a74947865905c6044401d88910afa0bec029430188f639fa17dc241018a09b4346834d0cea0c7c7d386dd201d07e632c84290076504c94185af03f2177c2b183f684f70724b50852d04224924139829904f60bec302918085f703040b7804b023243fc8ab917100ca0e4423f846927c505d60b78111087610a491f81c9204645e48b5812701b613740ba96a10a5a0844881911f04e60a6403280bf23f612248be4175a47e044481182e3026e4dcc7e486dd0482226c9124111887648fc0ba969f06020c1400e802501ca0bec0888f2101ca0b4c0e4803b00a60294181928e85f700ecba081c90256014c8a48f27014a3ad43d4928f05f617748d94111860a03640ba830102de5a7c171811125021bdc0cc430580760c140294e7f88061bcc26e917484f709ec88e43058076072405092948607477c0fd4301ad3e39fc180905d24c64142180c03b2e820c0c94580df06020c1478180a1045539feb4f803b2e820d4c73f928b01be0c0418280a1014e5b541154e7fad3e00ecba081c91c964144b4e8eb525164a3c17d82ef0aba028475b822a84f7447c08c912082eb10a497d908d247e423c23d843b212239fc01d9741039204dcb4f805326e641fc17180a1014a02dc7b8928f00c24a5406c82d301be0384072903320d649ec26e8175212609ec9635295a69a07ea941d28311214a1601d81fa912300ec4485283a82610a4999527785f25a7a8d9d3db0aba46ca930c54d030e1512834c64324c140ae02081fa82db40ac0b68175206140ae834902aa4eb00a41098211098e477a938c499279e4e3c263927aa4df16f4a094e479c8e3ac67588e8ea32301b4a22509b88661042514ca292136294a8c5c34706793b2e8c5919129853b1e7658ec72b7109ae1358056a4b7079cb1a5259821a2862927d14f2ce243724b6d24f12ee13bc4b6524f89e213f462345c78b8e4522917d727000d48968818fc9048a447a7c5c5270a2d3ce679d8f38952301940308f8a905b12049d496668f7b4b9411145cd831a125c91b80252725156604385df29c907a60f5955b279103de1a88a91245e0d443de8a77069a2994512834914a20b1c416882f249e2ae42ac855b055a48943a4874d24524bd435e81e925b6182430680f70bd611fc2e684a724de3b4c0bb8328a49f0d44548834d14ca130c512834914a20b1c3588747055a48969808abc8f7b0d445428a91098628941a48a51058e2a9c917924f155e52b49128961156a1ef422394191571493e1a88a910692294491784c3144a0b1c8c692db0e421ac42a98ab8a45f192c55e522586a22a14a568ab50aae2ae2910c1eb1ca1486e70585b8a39304c48e45201ac16256a196c225065943de1aa921b21ed47fe30893aca3cb53bc64951dd8b7a4f6a8ecc35b06d14726b2d8394a37f15142a6851b032a4d221b4c39506d205428dac4f914f146ce75b8ad2a3533c4caf54a299452426e84d8a6706ce28aa8c6d6ef12612da61b0835b16d145361568d24a1ef0d54195509b86b60d5451f4fb794ba0d6c5254f9da31e49e27cac63506193df689591050c0a44c27aac2c71ea707acb094f51858e584a7a7c63505a657aa7a6c35b27653d2eb3b8584983340148408127208d077e0ee81de8f173064ba340e981d21e2a7a4c36724393d16323864118913b3e2438ece8233030408c41178256045a799c4512d693bf632b9698973f008c5cf4e4f869e520a5c5c63317152de63408b78849f15a412740fb8ad203ea240c48127a1288e30f8a228eaf1a943ab4e4788f6391a70fc0cf25d92fde034939496bb12649b5402180422d72484c65d12112fd6350947497df10fcb234be980c25ac2085c41702152f861a59416979b0d34b194bbf8caa51da5d8c187023d2e7e00b8f3297171314a804b798d0e387a12ac34d04a92d7600a8e4e921319044844779934a1de2404c7bf101211c2569c04524410a5614a8ed09447189c31a862d16b925862ed84b10fd30fa42364785888210f49e94783852e085a2f8c2a50be218222f9c3550f01167e03b85378bbe4e0a295c5690b85139e0e592d689cb1954a5193a127b60a64922441f8b7e4ce20afc15f17c10e5e94b833c871b15749d0938b0b5d07be10681da82bf288c29b855517ea) (ReplayFast.packedGroup 6 0x1524211838ca35317748d4430d8166104a0c7c6270c6a18b4319863d061a037c08f80af031e489293bc213051609a2938d44107193cd674d8f34a44b15841098330872f1a341cb521b8852036c9d04cf389de33ca90bc7c52c62161a72fcf090fae1d3c3e692f506b6397cac193009cd739ac75841398c0204e2830c1a1076d1c1616783752a0e23fca5587049e4f0dfc1c080b49e0709a4815826c9daf13bc27e8956939b13bc4e64ea7891e382a606c195181a1a6a735ced7275d241e9698907260137de29385132e0650dc22994f4984f397418848b7841a56b2441c3531d6122061be80b4837b06f49388e6b2436309c441807701f613ac4404883942a55b44fd488183561a943208f270a9a0d4c2518f031cb1155614f9224837b15547358df70f96463c3e986bd0f9a1b6c3c8824124e2309c90d8347071e0c8444081bd0bbe418c53a41bd9a5e19042f395e7259e37e441386090c0e11f40de836f018622dc6ce45559cd637dc3e6879124e2309c90d85551a5241846a74555868e06ac35295712db61552440c3211102220c90b86092326519c303827901863a9a938ce6b243637dc53887cb231e1f4c35e86411aaa179c413860906a60a7c72c8d4c9cd739ac6ac522586a6396290dd21b244a29e42928a54a45b086cae15225a45a489490d92711722537466d52758f225272938c1510f96463c1b08647104e4926b6d815ea45b489490d8cd71a7213bc76585e71aa9489690d8c271ab237dc3e69229176a4f149708b2701e634cc8d78d4aa43728b46158c3124362b74ab68b6ca43730c4320921716da1c8c5ec81dd053e391c61152178bce30b28fdd6e9174d47961a891b3810e05920e2c4fd038939aeb6d8bb49cb31a940d582b6984f309c6488c2f1ac646cc6ab4c27a3ca396490b8c2723f60b3473584ef0c8213449168ba69cd70d9c3208f090fbe1f3428d92f5257e04c428a84c11cd6154cb74815e984f47948fd9217059a190461384d1245a2ea290bce5923ca47ecb748b6c9cb347948fd8bad1cb203e44d551fb98622ed432382cd245a03e44d951e597f62e04649864d058a48b407c897ca3670d9c3268d3f1abe130c41385531cd61f8a831c5e720c5309e6138c8723660d9c6a551b38c8e197c3e5918f1a96209c6a348d383564b3446987569e4f3c9c9f24df78cc205443238c30847b08f4607823d1bee31ba11ed1e506aa53bc61841d783ae08f28d1d4ab062145fe3c7879b2c5506be05380b1035d45f61639614a2f3154473b4f759eea059a8bac31b1e8945cea8792e103ba45b6079914ea2d3089c2f295b9298a4cd28b3c6f7214d453e47a95171c8d447e14f8e46a0cb0d44832453f8a7e09a288ec6330c6e486a881c08908dd43fe36d879ca0c34d7c96783d903ba4182849c1e3049d42460ee92cea11f3a3428b508d810e23d49e995a9250e059a83fc393044a0a7c9a7506b8e5e4af2833c5df29bd383e91482ab1c1d41962ef808704dd418e35e96510c1141869e995a91c8e035ca7544bb869a0ef2065c0cb097541461a5966320e9411631b9074a08313bc6a0503f8f664cd2819c195275d40be1a591a2a01f13bc5d34fdf855a1c4a7edd3032c1a4cd27e4c34b06a22bc274ec233010e3f241e583d51d393f261a58be100520ce4ad34f8da89a3c3c119816a9eeb56840b4437382e22f6492e828708fe03041b94f718bb611d27b6c0d328b93d86a17811e9ebb155ca3e4f579eba3d5a7a7d13921b2162c8a54f458d4a0d3c95141c581f20712793c51b0ead3c8610394048fd3176c3f44f03853e4972767c5012445373e1138dce9d6b179499a4eb186964f82751c65d063d39fe1a882689caf10e42c24e4b8c8617945ec4e4786a2021c2ef82709c270d442ee94ca93935994827486b90d642b2448c6550cf121ae2c590b68f5317943034789834e27223afc0472b81039e75180e723aa0624ac747538c6a18ac31886370b6a21acb9146f7a13a19cc85246f384020baa372c3e92e151b5607795d48d7317a425286068d5f1704aec85c10cea189c2c145f78ac207242c045af82d21a4c23a45a9adf25bea2d2c6d52479168e03594628b431a242a2452d8a5a3e8c0618f968a5b02ec05e910a8a1b090c7ba448987ea0fcc2ed93da88f30f1c21485a088d3459c8b6841722f1101687d84ed19f5036e06d87c487ef00c420b8305877e044c3a983e0801f3ac4089400b89ba003c0058404860701840338f6c86030d2419e42fb8c8a3d1213dc06500c2019c7c642738d721aba108c4dd1c8d07e626c904a82eb19fc31c816b898e131401440db8076014c052928f01b607240b5859b0b465aaa0b5c175038605aa0bad69f0076014c052928f039249bc0fd416b8076014c052928f01b607242d296aa822f177c35b40db887a036a08ad10909ba4102088c47b08fe11e48b440dba47e036c0889065247e49dc8a24111807607240fd8115053249140e493cf0b4616242d4813704f61054214811101b6045c23d803b2e820f942be83e902d601b49778f4f24ea1d7c7ed9063208a1bcc06187590d8a05d47b0825d2c3105d6016807482d704540b580ad271105ae2be83e5022a0a6492281c9279e168c09b827b0852036c08b803b2e823d3c9a6816b242e03ac02a91b682d70f949e785a30b120a6423d804f082a392c8319045207e))) (q (ReplayFast.packedGroup 6 0x43c174487d8a1e063493945b38bb64f64b6542fb86ce51c217ac2f50cba0bec4b643738c8e4b6217dc2f50c8e19843e5918f05f50bd617a8373183a16cc574887d02bd16ce17a815f05ea0dcc2d98c09279225d23fdc2ad260116ce17a837314760d2417a837312ea19943e6922902be03e462c8c5118760b740a280870586306c0d1816486e70bd4323865f0f9a48a41b987fb0b6625223fdc2f506e62674497815f0c8e197c3eb874f0f9a48a48b989ba8b6755cc0af437385ea191c32f87cd24524b9c0af435d83d6543a17ac2f506ba25a4156879312f10d761ae82f50b661fec43e837315d921f633288398fa61c2c43e4373864219943eb874f107620e415693c10f262b841c9864506e521f615381e5044516ce5b58adb03ca03e4a47435d8b660d7417a82ad0f2628fa2d9c35d05ea28aa1aec35d0b660bd433287d70e9e0d4443e80872c124f04251819528c223d49b6816490fb1dfc61f47fb96fa1dfe15687928be7128cb04435d8b660bd41ae82ad0f2631821aec6650f9a1b6c3c8855306ba46749af81dd07b24ab22d9c2f50cca1f2c8c787d30d7a21fc43e8b6b18421904a3885e70f26566c13c817f0c0e0abc23e86d70776117e0e2837086bb154c0f5919c85eb117c17a891f0c8e197c3eb874f0f961cb43e986bd0f9a48a448c87ef0fda4f042d982ad2c1203041af835d272a182222fc2f50c8e197c3e6922925ce4eaa18ed57314190bd6323865f0f9a48a422f82f51d960c744a6957312c90c76765903312c90bd622f86470cbe1f3491482f5127255cc4a842f588be191c32f87d30ffa1fec4e7863d0f96463c35e865d063a17742f989a128e2179c3c9959b05ea05fc1b68607053e0abc77284a308fa37ec3bf89911c8e1e862bd93d28eff45242a090888be7117c4cb45b38c8e543c91686ba88bf273c323865f0f96463c3e987a10f9a48a432e831d08be16cc15c82ad299e39c488692e70be51d4e461966f276117ce32e899526ed16ce22f8ecb139e191c32f87d30d7a1e8415694cf0c12178c81986470cbe1f2c3bf872d231e4ddc32e831d17a217cc0868b8f27ea0fec2d985bd0a12348a2d9c7530b6540ce15686470cbe1f5c3a787cd245245cc97093c10d7635dc99c80f32065117e4e786470cbe1f4c3d0865d063a117c15c93c7299e19745618b9d0552443488789958b7a142222fc9cf08be191c32f87cb231e1f4c3d087cd24522e8ca6794712b362e741b3851b0aba2dfc4ca8f8d28d22e4a22fc65d139e0c74323865f0f961cb41629685231e1f4c35e865d08be14246918cd3114e33f435c94710f26566c0bf836d055e590a22fc6470cbe1f4c3d094cf08be17743e692292695117e22f8cf6a7a30aa458353c78c8e197c3e6922925cd4ea647a89e19c8e3db483249cf939e2784323865f0f9a48a49b292e1143d27864e786470cbe1f343c892cf03d64eaa4e7c6470cbe1f2c8c789cf13c2273c323865f0f9a48a497393a88f87157c3e153958bd237ea4e7c6470cbe1f343c892cf278e1b6cb6d8ecb24b6273c9ca53c7a78e191c32f87cd0f224d7c1ec92cf03ba154c36d922927a22c440f58b92a7c709bca6c8270a7c3016c91d86132b694f769e9909907054f469e88b0d2ae62e6a9e8d2cf279f07ac0f38ac295db2bb4ad79470a79303e497b4995972e4b9c4ca53c78c8e197c3e6922913324b9c5cd53c387ba135a9ded50b1429273e4e785532a964ed60ee83d91621348eb488d22a55b2c445b74147803a051a7c6d32b1f191e261a68788a41f19247a14f0d81824ed213fc0c104fd39361818f0c973f1a94907455f804a2e7a181c55f25590bfe031830281d30bfc07441338d0e1a14138813304dd173e18985ce9c2f586cb3f45218d4239320bcc1790a41042e05e810a89cb16ec2724257853e385a0b9c17304ad495e0c994ec9127495c44953b588f65a2a13fc1730335071e13f81c6a75b5c44b824f5d8c9e3d72588d065162256a29d5ca131d96289a9d4cbed16ee3b2c5cd5397a26a44f420b9144a72b2e4c5b78ecb17854e462ed8580a5cb13bc27e8980808f006c042804729c90bee17d865d139a25b449f92e508d54e3e0a890630fa54e2e2a9926b099a1ac2820c4f920814e26275854d04e54e161ad9470a7032d046da822719554aae2f387b30fc64aac3044eb78356579407096c08dab1a1431c8eb70da94df60a293af119a008c0719550a0bf417c41349e193c22664af089e49d97179c765537782be2e74af08bf2a6df1a2c3468268a6db0384081536b8466076a9a5d4fb23b94c7e2f38de68b674d2c2d9931f2d420c0260dc3491099051e1a48025002e5474ad98231028e02d2603cc0718351d4e3118752a6975c8c2d996a12e7525c627e897093d713f44f55339987e4c86677835519414c661b389f4a6273c2467e52fd83ca2c620dec65d03794be6375854aa5df0c6c2fc52ed8c821a6a972c361104d4b1e09880712d814b0e0d58076a55f0d4497f52ad87ce5c2a93bd29724ed4a8eb2581ad069a0ee2022c041008a05a294ac55d27420f1cac445d7844e5bac9b685d6a50f0b3c75651a58d4a4692941c16b0a254a061679598a3db515428d96b8888b0fa4258896123da111221ac67f25fd108eaeb8423086a4892938c0e5243148969ed868b2bae1534938854a88474f6c34595d70a9a) (q (ReplayFast.packedGroup 6 0x18b47ca40e794fa505c073855d011e16f4b6c893f139a5c3432d4425abf6392c4f541b18b2a10e4b6c40e7a816039a0d2c5bd282d039e04783b10c7a2de407385dd069a468c134941b2ac206941bd955f296e158472b41a5869a1a941dc8055034a06b40d840e7811e2de41d894170aba51442de865901ce1094211926f071a56b40d281ad0dc6423c53d4b7996f217741a68ea504e12de60478101282e51442de9343224243248128fcb04925d12424d4b32bf64102047c65d0ef2023a187d507027a5af4299408f8cba50bc047829f28aa1774a6d91f7288a17741a7863d03564694a0d8b79061e015442488cca8ab023c14f9445011e1974a178e8b0d4a06ac284854ca88b35f43c98d80a85f023ca05c29f21132a0c3c98a8698770b3c1a3837511fe226c84446ad8a325a1c28a408f876218f4047855d0d5a0d3c61d85dd04d209c42ca808125af1964ae883f307960f1ca79945925ae16e261dc6ad1876069c02d4c3b869e586430981688d5b29f4047865d0d4a58c4aeb8c3b0a120b460be854c83df0b440f741d78cb2226c11d86ad03ae02cc88e52b5ac621612073c659059e0dd447f95071136039cb76525da8b25b64789955f066138de31e85810c5a1a52285d56100a9023e047865d0a1612e42e49631285e288c2348d289c2f0dd4aaf48c385525d12047c3b10cba023c9668e5906f614243ab8e37173d023e32e83b12c62230c0808e170bba1a14352863d0b9250bc319862703ae1424812808f1f225d1270bc6930d4a0dd41dc8c3b835a016a461d6311186161a1d8c3b1186e0ec4a2e82f5069e1a940d58c3f2ae230ea3e1c3ed07ca2f823b5c15f2ae22f0a1d8d45d0c7a1f0c2ee83b105ea393ca3a91a51ad90ec6a3b945d0f860d4421a925d0bba0bd432e8e170762191c33087cd25ea4ad4079876b0262325c95f8d8087630d441d892d9a6e609c270bc5dd1c9e0d4421a9729028a502ca6d95d10ebe05ac70b525d8cfe177431e877d05e91f0ea3b864725b22caca3b864725b251743e194770c8e19843e6922925ea0bd40d5834f25c203cc0b1813128891f0ea2e807705ea1f0c2758b9f09461d5c966864724ba0a7c72c83771c6d1f0ea2e82f500ee1f0c1a79477261e2d14a2a8b488f8701dc0d5834f0f8551dea2e82f528c651dc5dd540b8abe55dc0a296770b2a0fb41f2934d1f1a4eb4ad5823303260ddca0554778bba393c31e91a528eb18b42ca8e912db1518e0af8ac72e1a2f0aa2eca2f14fa191c33087cd2452285c16282f50c7a29ecac6867f2e3a27f2a2ac6a50cba179c773c31b1dcd51462de95d6a89b033c138530f8c8e4c3cab951a38bba18f4700453f8946491a105d297041614fa250c54709423b7284bd1a32735279e1568e4a928f251cb8689e72b91251e4a3809f12912bce33287d30d7a2bcc84b8b05165e4e145995097aa921f5c3a787d30d7a4db4a2690972e1a5252a26ccef1b163ad46c74af398e22bcc64d9334a88b2b7c59992bf15e5510694b95cea85f17242c1541b8d4a478aa0cd5a3073a0cf2a0bca81150e027c54152398bb648e2a04cf611cba4c9c05884570a2d500e736851107054ff677d81db02e94fde2558474a7eb3bec0ba53d980da01a405080ab2e1d4f269398612a78f4dcc09b826c811f023ca0d854ca76b00f48e696aca38b141c8e25377855a4dda8bfd17f259d4eae1f385b2a72b03d400948fb91f6094a9bbc2a9162543fe9a890ff299d311e8cb854c8c9f4ddc623864f18c94dde32886531b5549ce97d927300a54db61548bd8a6a72a8c2f28aa4a69701f42385239a47216127f0d22f1fc148e61e693f6a113422419f47a98f5248e4a0f53398bda4cd2652c607182f128c60d4bff89de32920bccbff2e6e305a06ec0dd02f1062e057823903154c7e2f68a809387270c05a438b867a0e2c0c5c33d031647aa845d01b20ba049c84552ad93da179c4f85273896e15328cec44108e945ae84c847097fb2ff41b3836118e12ff65fe835b182145967ba808d014648d28b1c0b329c5350e6c08d7b0bea35f2436c5510b1a21b42b64ca99a8646746ef4bff997a34441aa8c5c93bb32a44ee836717fe31ca234c46922d6459420d9162a2d7107420c916a8117022c134526b8f0e0aac235522d8256411a8f3c6a10cf1478e33f8694a33b17b46eb486f8c9221ba895c5e5263d43b6ad88514a1d70ec4b6050338b9640ca765c67f0d0a0154b6a8ecaa067142c81942e5a09a44ac17290d6a1d300941fa418f8aba063a844ce5d060d40ce6a8914891231a8c448500fa1d643a420b90ec9f17006c20741fd8af607f2765c47508b116762ce8e0a87a70f4c8f18e0a9d8f4d4c967449189221522745c0d71d1538fe2f38e3e9cf7179c2f28dac9ce33a6c02d4da38e0e088a475c3bd076e23ac1468e7a9a4713bc27c8d26983b05141a590751f1605ac76e803e829b00940a64c1b8f221b6c9af95f7063130261678f3327cd2f468f38da3236d2cfe723906505124a42576c14300512ba6723934f27a60e0c0e5806d00920f24b3a8be11382535a515c4b129a1273e2ef906293770ab4ac549a1855209324cbc1dd256d26562a9926b276a4b3a4bac5570bea4e1a388c4ef167d0a0676683191d860a04388496d86aa4b8a4b4c4f9201d230e32e85c890ff48ec749827086bf0894763410f86be) (ReplayFast.packedGroup 6 0x8940ee942315e6072c365802902ce0fac0988559235e16da4a4c1510cc2191c62e45b78f224bd4967815f0b6e3b4ca42444d8416099421d80872d8211340a280870bbe23d4b6080e111d7534c90c94e4889b082c132843b010e177c47a96c101c20d3c22647c3a67e00249b88382889b5654081801927c510ee07d820b00ee113447587c3087626ec17d8ae491d719745ff925512e22f1c1669614889b082c03b815f18d64f144a481c515f90a4e312948681f7082c96681ab0d4a099407d80870bbe5b04475818d05264dd4226943f056601f2149c1ab010e5b040c685df259a5c04287934f1cb20a4c9a548eb835623d4a1b8bef0ead03ee132820b0ad203ec2758b9f096213e40de40fb841606ac352834f0cba03ec4754b2d869e06ac475c31b11d5099607381dd04ca2cb43918bc6965b19943e6922901ce077459687911cc52cb65dd8265841615a44d180e70cba0992579c027291109960d5834f063656541328f44936f13f44db49cfa5b621ccb2c47c38f862f924d1c1e101cd082e10582f487eb02141fa420badb6289c0a8924913460d343e989cf041527ae11880b4938748a41ae49bb82a21f343c8949d1581268e0a887cd0f2215a42fe92cf02be4f145044947915e3e743c748498946593a140c447050106de2f681b68f874f145a9478787ba268a3bfc351211907be2b281ee8dc70284951465b887a486a2a0c06d1d39101620a8404829b0534a7a44918dc6285a176c0712bc9039e32d80e70086361a073c4912db6039c0218d7881cf1244b6d854103561a94073834d00860bb23b5d2cd1bee270a371c0432db629fa2a0c5410cb75b6c2484541808629fa285cebf2dad12462488bc289433e6c29844919776039c50b81ab0d4a0d34ab8815e861f172c77942edaae2360a073c2ed061e039a176c0e7092255b41764491958e10ee0a8843983ce10d63e9870b27bd039e02180e71b0d0aee30887b324525632073c0e700862cb453f81510f9a48a46b796bd1932514c5de40dd89160372073c0430116039c02182bb061f2ccc9e28bc285772fb4630837316b5039e02181510f961cb432086a50cba0aec1a781ab061e039cab681e7233e18545b7831b12aa0edc1a992bd176d0ec6154825281cf05443e6922901cd0c3e59682edadb62b1a15dca7f04175b6c50b40e7977a55cc61c408b9af25b6c5dd4051869e478a021c30f01ce157415d85950bba477402883b10c7a010c1a882ed208243ec212820b2965010eae8865927c6010c96b83f3011609a41e3807b057e4f2c10785b8884b13bc992433186a210d2187c0e70aba0aec2ca85dd23ba0ec432c80510c7a1a0416783491cea5924021826f04e20a7c7b686810cb20b3c73a8849008605a484442bb81ce0aec2de945100a2197415c831f221e49ac32e831f0b7a10ec8a442bb80a2039c32e84250cca1f3491483b10c7a157418f843905760cc41878490857719fc2128659059e513c15d820d250d124692889911726071463844399aee338c3bf8d7287db029c74d911c8663518c650945316650c3e3bf815f165e397c64e42ed94ae0ab484442bb94ae422415589fc831f426494140e781ce014415d83510cba063c353865a8577063c073805100ee0aec6548d81232633cc1ad8bfe857735f46c08ce5270a325a0d8c2cf184e0cfa0c7c0510cba063c0d8893f25ca11ac4e6820b8bce23e20d8c0e703620d44965818f07620b3c24882bc8363063c028865d127e11ac3c391c31399063e0738051076218f432e818f087217741a881b10b2a18d4313856104160c7c17683310b4e046c15d41b181ce10e41a8818f00a2197418783b107da4b2c21e96d91df65b6431385dd0c7a0c7c176820b24ba0cc408d81b08417082c93b443980a2063c5794381863e0ae47d2418f81ce01441d8863d0cba0d2c21c83810b2a189c18f82ed031e39749b981668703039c1d882cf00a20084187843909221774ab0863d1dca0d2c2fd850b00461f0c1c0837f232e1b8c2a0853d08521282371c0e707620144010830f08720d2c285814102ca01ec1f680528a17177416783ed269a3bec105936a88730d2c16784390abe3ab400c81031e5d0c3e69180510cba1424187449186a20514b3b83430b2a08cc356875f02d510e66bb86650f96463c3e686db1ae256646b94425a96643ec82091c308cd108e248854c861f172417bc31f22910bb618f84388577557c0d8d30b04d1039e0288a57150e4c7c4dd40518762023c073834f00a21574a2885bd0f72477432c96d9036201dc15d81f703de4b2c1f2863d27ce1b549a642bb8d0a0f9432c855d069e18f496591b727ce49c436a95ed22ca4d34a04820d062106c632c85bd0356108a028c0e700a20aec04782ed073a1b8c2ee863d11a6469431681b085db039c02885dd069e4b6215dc05101ce1774371834f0c7a4694a0d850a80a3039c1d8830f06f60dd4028829f07420e8c15d80d70cba4e243b54051861e1b8c1d8837503ee0df41bd835301ce023c31e92cd232e3d14a1b82f305da0bdc28d93e51aee157c29393fd00a202d2187c9eb01ce023c1d886e326c64e3414f865d0d4a06ac2fc830f0ed6109449f476b92120d3c32f87d30d7a18243b58c9b038a251c4df430fad6e0c3c25b943693d7039c72c86e39afa360404f8d7a8cb710d46b644398c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3456940eb81ea06ec01e8053019e03aa0ddc0f50d524934067813700b6014c0dd86c308820362361d159025a405a0ddc6c300260adc7eb82f90cda03f40dd804d00564dcc06c84331832001c80a86ff203130660968faf00c245843638e688d87454409690128d5303d4075c0eb222604b43ec8ffe81eb1aa422180f5026e445207ac6a9088603d486046a9ae5e184c02d80591ffe028c00b8127023e410a07ac4310886494c00982b726e606548a99157222a3ec401a83bf249a018480d908b1cd20be436190e701ea1aa22dac2f91f010ade009800f063503ae889812b2085004e0ca80130b6a306415b805b00b2028c9e6400f801e03ac009c013225a04b43ec900481d7003c07585b58c260ade221912e81d7003c15b80d1019e065405180a51dbe18ec60c8121023e008c1698dc301d6084c93d8f7c856f003c0298039200a04b489686e1225d004e916912c801f18ec9b980130b12195415b803b01b61f1402985bf014e0344765903b0862455c9d085b5001e18cc1208caea077457c096812b20361f6482e4ff3ad0241aa537d055024e404a15bc013056e16fc339905b0c26016c7eb80cf05f219b4377812d20fa086c85f46ef9ffe086c7f3466da1ca04b47f942b7802616249b98fb121820adc88a82490436439c2d4800f22ae10c49ff45a9a2be4b5c09582f920b9003e9b98fb11d02494c8ad800f22a50ade9b98013032a4934067908b2036016ca3c8e5d02c21bba009c2b70ce6065453782b724a619b4339801326e606542809035069e0c542d480530142029481d94d32d2a1f649f380232e6940ee9b9819502c239740ca908a8b530d443499373032a00ec01c858702c239742d480fe988f3fcc093903a856f004c9b98195056e4a2c8b242b7856e195c0099373032a311c87a8674988f065400982b70142029c9b980d122ba028c05286712eae49cc2e08c47206b40d40b44c47832a0d4462381e10b523dda85cd3cf173607945864f77a17a42ec7bb90b90dfe42fa939d373032a184c8b2d1651fad457632b915d213619d28aed37321eb1a3487a903582ca0b460709694856f004c9b9819505a2493418a86a3056d0b460ca8fd723aa0582009c013032a0b44339850114df184c02d80590146005c08f908a85a3004c35082d10cea195c82d81211fae00e493942d180261a840ca82d081fb42fc0968fe68027004c189810101fa004c1898101032a19cc090908a81ff3f9c093903481fb04847eb4013862a195c0098039251603fc07e80a50046038cb9a401380260c5455193731fae0be406c817d2eae457480c9017000e404c37f841d202a10cc537515d825a3ebc872804d040a080c0168061025a45648a892690d8e1b0c0b9915d22c210cc71c5161a2a245541df939481b3457c096901a80270c545519373032a19cc74092530202406c7d8915b22a6422c01680611cd20be436386c321ce0134102820302e64584993802501b2390c00983bf22ad416e02d80590c26028c00b81251faf3f5c093812b20313f5e7eb812d20b54b5e8af812d0256406c399905c8cb7196c99952c78d1a1a2c15c9309274a09ba83ec5bf0ce6016c88980cd025a41f2951c5bb2db14a1e034806f08e14a0e1568906a4ef4cecb6f526f8bb651ca935c21b1d26442292ec6a51dfd49564a582271315112ea6796e325c10fde08987590d8a3a3c0f383f68243048409180170895494615482ad127148c615689f8a44f0ab49e8521b81664de2903c05b02fa0334b525203ad4250ac13351f7ab0e4e6a874c01721d1479e2f68fdaa3870a3418051b9a6e6513402d519f80b60344b35418b8316053caa851978822103c05396c49873195c8f34183830630e28b2ce5d02c1448634690f502ce0604b49500da372403288ed6f1129543268059007082e4022846d7390bda24b2844c5bb0ced4186736934ea06713ac46982729ff708cc0f74fcb86a601527a0c3511e813e962ee93e285bf480c16f4e9d9e2600a40f98e4c8fa30d343e883b3194a0dec74e45618bba15840f885849f3b19fc8334f9b8a3612fa784c6570d4219da1e8ce392d1e103c1e885128f53197c3e986bd0f51175e78487cd0db64bd491385e70a36175a7cac6bd2c01288e51192410afd16b616785ad067d3b4e2ed93049d7f0f9c1f793e69bd717b46f54ead83d6079c56248499ada2f4c6dc8db50bbe021c0f588492e0d138e78b84e329413a962f3917e9d3b01fc05a4e6383d62b4272fc1eb02bd395e0f381eb159938fe0f581e7159504e632b863b02720c1a70bc007245e09247fd4df783ce07ac49a4d838e4e1c8438e92c104a64b1cb2c4d239ec2481c08f45cf859e0dd42e7950699e7179c6af4ca584da09c40e58e1699370d3c18386cf076651640ac826c98733974876437d869e0df48304c278cae18ec3198637289d305e3bd84d690131efc404847297ff179c0af43eb80da01a4136411781a211d2042c08507d6045a5f7d55f28b20c225bcc5e719492cbe91492f5139d2b9607d82f49377020ca374265810e0d4447a826502c925c6043894986a256522dbc14123d512ce2599230889b179c4138e3f182e1f8a21dd4e124690996070921881f7082c1a78265089a4b2c0d381a10876177c04380fb0cba15a418d903312921f342db82b327ee0fac02945b7a596021c2b4934f1c8e) (ReplayFast.packedGroup 6 0x34fc0478d3b0bda464c1a9953301fe334c5ec829f1cb234da102c22726d24b6a101c2a7022503fe6a0808f1a7617b41018bcf184a03fc64282d11a7e34f40478d3b0aae54cc07e8d39040a1ecc3da86db0f1a4d44416858c840b1a0499a8b190bba0d2410242d1859e023c69d815123261f4c1a986bd266a2c64180822520d234f213bc2cf288206c2101c20301fe321434080fd1a72079458c85dd069234f40478d3b20d234fc102d4cb1a6d080e07f8c85011e54cc07e8d39044a080cac8835306c23094167830125f9080e11281dd053e090c58c85dd0eb903fe047953301fa34e4163835b01fe52bc34d81dd0fc61fac97a874f24ce4c045358225053e090c58c85dd1cfd03f607e83e1190903f6190808f1a8254cc69d85511a7a17d40f5856d22fe3b1c436878f0f320894b3387750e1a1d644ba858f254a3094102820311fe4c1cab58cd2811f09dc642808f19a603f4351863b05a2078c6934277974e09dc69c83e183d60b1cb098d3c811f09dc6a08d39011e32145d383bf83d64a0a047c3bf184a09dc6a08d39011e178c5d394c313861f8a1dfc3bf06a6023c2f18fde877f0b3c13b8d411a720b4404785e3060234f41128df9068b1b6c3d994f881fb09dc07e42fd859e0c0217ccf950e4d0b4658c8ba704ee34e404785e31cce1eccb0042bb9cce40fa13bc2d10b7634fc13b87b50f9e0be213bc08f0bc609dc16885bb1a7e2e9c15d8b190bba0bf4006859b0cb20b8c2ae88bf117a182430382ad05460abc669834d1a824654a33817f08fa1b5c1dd837125a6077443f859485fb1cac3eb82f982a2350215dd36d05765802178cc8505cf0aa408942d184ee19642ae82d116321774b6c857f01b64a52168c2770482349c15bc6590aba0c0cb8583ef2b1259ec2444277811e178c45f88bd184a09dc58c82a9174e0794ab987270e421c7435e918f04a63504326869b0d32182c1b6817f08fa02f48dd4277984a09dc2dd8d3f2d9e1f3491482b703ba543c5d342b7984a09dc2dd8d3f2d9e1f5c3a787cd245217740478043174e29ac8b98e47010e334c15986bf26e211c213bc5dd184a157404796d90afe3c4c0ee8ba7256e34fc32a95db252906f60f595c70e3648243a8958d0c2a50c20ddc2ad2a7904669c88042811f04646698d3d174e06ec14f82a9055e0a8c58c81bd184a023cb138d38811f309413b8d3f174e265c0478e4714d509de2ee855d0d461954a5185bb25464fc433a85b1248a02cc75c41bd99a62e9c2c488bf117a35042f381bd1a7218f479f85dd1a7e05448c994670fa605fc35e860708fa4a349328403013a1df469b41bd83d652748bf8799044a1cac47f92d3190906ee08c8cd31a7a2e9c0dd8d410bce57ec3048d3f0f663cfc3c8949d1a7106ee69e8ba7037635042f395fb0c1234fc3d986550f22527469c855d0d6506ee612811919a62e9c10096a11a820b1469e85e72bf606ec3048d3f06a60d9c3d987b5190a1e44914870923165274ab9821d0c6a34e458c81dd254506ee326905f05cd046669e82ad1a8257ec69f86550c76179c1568ba7071e18243d987b10f761e448c7874f293a530c9808d39184a3214a5185bb0d020b3c705921b2249044e0f2810b849a1d04a2940fd9a8234fc69c81bd05c605443e986bd01fa03fe2f38d3c81fb22fc45e919328ce181c304817f08fa030c13c82ad0dae0eec8fd837081eb0ab41548b0c81d708acb5140d9976a4b4c64940c7ac2e2e42039c1f303e200a2018c3150cae0c7a009d5ab0689003e9b98013056e03ac01880d9021603f422186e100b2028c00b8113024e003c08f8f5a801f00c400982b701d6036408580fd0886016400b86e10146047c00980eb0062036408582b701fa1b84051844300b2005c0898127023200ac0be80f5001e29bc07f905720b2031c03941198386047c623821b01fd044e018937300260adc07580d9021603f422180590056005c37080a302fa03d414f800f000e3f9c809901704923a3c063901503861bbc08f8c46818f105c06340fd9fae03f417c821b0cd9042e06c803102fa0adc0099373007638cc0298fd70146029c17e8ecb021618843198f60821703640188e3326e605f401d8053014e3b2c15b80131fae0bf417880a3023e008c75486390ae6508a06cc03102fa03d415b8013001e4dcc30980392516110c21980a501b23ddc18f81030046038475d94232a0e0d342bc823f278d036630980eb043600c42198443082a05f407a80eb056e004c007937301b2042c08990e322b20be40959058822700bc9cc86cd018e1d147869150821716d48d640d9a1c2455417c812b20ad031e363875524ca0efc08983e10b1214aa018c0f501d60adc009937322a63ec40638613251603448ad80310b52430408c90e7049210c417c915720ba0a8c0854031a6e603d4063928b01a2456c3098fb122a603ac06d90e7009a09dc0189157086240ea018c03108f61f241689076818f03d48a993731f6200c407582b70026065406c908b1d020be48ad90e7009a09dc2d487c5086239748ab80c720ed03d69299631087a0364b18843d247e456c07a9631087a03ac0dd85a9843643020ddc0132c6210f492981198b52439a07ad373247e00f402980a71d960284b188429087a494c07582b70026036c93890e704ee455c780915f0232417417882fd01be)) (q (ReplayFast.packedGroup 6 0xbbc156845c85df18bc501834914961174177874f26022aa2177c2ef0f764d4c304462f85de2a8c256845c8ab30a9c3868222897b079415384bc895b079415384ad097b1ed43848222895b3ad4552445d85de29741a6834704da292c1638a031546563439387a3198a2a92177c2ef14ba0d341a3826d1552292c501833b15423cfc553843b83ca4c6a19dca4b058e280cb0a8aa485df2a9421d868d0d262a5419d8a03143a0d2452582c714fa3ccc32c86911ea62a84a56855d05a25a8c2dd94692b120bbc0f8971b02e910ee19d8a03143a0d245258a7d154e5b6c5508aa5295a35449c28aa88677090419d81e1143a07941538241071e040449482b91fc50cee153824114fa52b415b8aa50b7635445538793155109b61a78a1c81cb195428440e18caa19d203fc5dd242d01f631694690bba01f42bf83e924761a1c02b9731014a380c136407d8bba01fc070857b04ba01f2070c6870c6218b4312862f0bba1b0c1f4887e80ff18b4a34868700d6177403f826f23b63a4c39e407f8bba15ec03e862d28d201fc029407d8ed211d2035c63d06a2021c01180e511ea46cc070806b0a6e5c941988ed32aba148c05780b11d9608fc830406b81ca23d41a891b301c201ac365906480d701f434180e511ea0d448d980e100d6021c31e843b00e60f9c79b95a926fe0ceca5a91fc8877039447a83512366038403580231c8e1174ae58efb0b2a0f9c014823308751176723828906a203948d9807d0d06008c31e814528064a4203ec0e511ea0d448d980e100d6189c03e8e471c9a3a4c2ca415d87060574289443ba61248d203ec43b01ca23d41a891b301c201ac043807307ce3cdcad4807d296a48d203ec0e511ea0d448d980e100d601cc1818667010e3cdc21d8023027a01f4353443b8c4e51a431580e511ea0d448d980e100d6008c0439065269e07c4039930927ba3cdc73691c32469039604383510bba18f4072843b004e009400d8f3727ba150c340845c8877039404383510bba18f421d84ad0a864b7caac443b81ca518451581a900ad03960118e110876021c1a8863d01ca1a9c2cf972506624e4cae5802508bb040c7ba40e58046384421d85590606039221dc38301aa12f2072d71b0876008c70880e508b9156601185c1294e1e844f0443b804601cc4f040e58046384430e89c08047021c1a887550dde008c0f981f10af656a49e9848d0eb2069c0d0964b016a4d3c118843b02ce0394012810281cb0d440438755004607cc0f886ef0af656a49e9848d0eb20684b25934f034e02d4118843b02ce06ac014855901ca43b221dc43b1e6e2bb23acc9710045099647a9593236504ce34094b5246d008e0438e47004623d41a891b301c2021c2ee826511d615840a28fa480470d442ee863d075218bc312862d0c6204cc29186c3004648640b346ef8eaa021c1a885dd1e260c0c74e86ef002e2f342c38e3717c20e94132475580de028405692cd09791bbe18183511d3a221447a80e1236512f61c195a907d212f230ccab50dde18646e2464f8466093a30cc3530c9e331c30c8d1d1d6231941b08df28ddf186468e86ef16be0aac1c98747231e37cc6f78d93104d1bbe6c48df31b8a193c663834b0c3234740a28f3b2366364c60646cd83ba1d3c8b646c78d8e03cc96d872124524b043a4907f1c451b1e043835111ea059c0ca91c88c9f37cc5f886191a3a193c14f86c71b3208946c48ab5269e1b32363c64f0c32347455a86c70d9b0aac5af46c78c9e077414f8e471b11193e30c8d1d06b60e4c483874925ea388c11281dd156a36248328b5f044e37ba0efc35b010e077c3a4922925ea4b6ca60965883bf54c49808195053e46cc723813103bd186655a864f0c324bbc6ec464f8c9e331c34086c70d9a379431e85dd156a46946ec44ab89560e0a366cdf30c323194326835317e237bc41392750fc5193e363864f0bba18f41a68dc528363762327cde50c3237bc5f886cd0c9e154cb2a878f29391b362618daa876355cc0f287270e3a0ec2363cab517e237645af8d890dde1c849608dd90d4a2d7c6f786cd0d8e331a377c6ef1bca1864a888c648e830b1c0f2958d0552360a30ccbf10c321a946ec46199be627a43a08cc725b61cac1638ab5069e371433f8dab1b26130c30c8d891dfe37942a98dee8e832ad4b5e8dc48ddf2fc43528def2b0a331c16386c70e6e4824ac646c7858e089cb75832902620d4c36346cdab0a093c6f246c79cb206ac1a7924d02c51b0e31e85850d0a18e235fce5f26c23ab22b7c0f90add1ace9b28ae523191aa6301805a8cdb166c14c928e8b8f385c7f045039aa2140c2e340098012127c2a5460ba16e44441248fa88b6b07842b98e968b5301140fa45738ae65b0c0f58ad48ae75b0c5ac452b80361a0491d8057014e03449258eca891319749d580428817064c91944038caa565a03ec2310466572c03e93dc87c352ec96d4397821a4af490687310a361d2c8e042f18cf2565c1cb42d18caa4222102c55d0b761954ac4924501660a6420594a2811f023c5d340ff83ba039a07ec2a9040e5b94ab9408f9a8229ac16883e11632023c69e807705e1023e07f8cd303562c64351834f011e34ec2f680fd1a7234f42ab8205190a56146934205858e081443992b087c303fc66982d10d4603f469c8a6b066234d2168ca6b1a82) (q (ReplayFast.packedGroup 6 0xb660dd80d505ea35fa0ddc0d503760cec1958ae504da343c62d82d918b6343c6db833b04da0d440a291af17c637748d980f325e6065497081dd2452391c3a494c8865703540dd833b065a343c1b48cbb06562f8a1b4cde11a1e09b41a881df17c50cb606a81bb06d20cb4136833b0bbe0d44688938f1a190da619d85df04da0b3c35391ab08aa09b41a88db9271e36d21aad6db17a50cb606a81bb06760cb4b6d8b86865b06ec136832d2a5e0d545f2432d86a205448ec835b0f9a1f5c0ca92f50e9e46cc1968392867709b40358d0b1ba60cec1b48cb707962f7a196c29f02620cb49a7436984da01ac6d98351028a3ac48d98dd506a606541b443cb84da01aca868355858e199497b94a50d9a1f5a19dc26d00d60bd46e9432fa5b61c8496082c706a241947238225053e0cbca458131032a46ca195cd7f1b6e09b41a88145235e3ac48d980f306a606541ca8749245207ac17042d999762f8c1aa86c6839b09b41f395a8837703545a8826d00ee2be45858b5306b6464c2f38b4e836b1f8c0ca8b2e81ab03545858acd04da2cac03b8af9036a077472b8b4b0bb65a8c5a68f4d16a506d6136807715f24a0c5a940d5867619fc31d826d06a20b64035957701aa05148d783cb2366195c16789e123d62bcca118da10a822b4a06ac33b04da0b64abb85df00d60d441958af3284606ec0148da11376011409f80d5036906ee13682d900d655dc1958af303ba06ec33f863b0396073c0e481cd269e0a7c90d930926160bbc5df8ca9079a195c6918310879b315cab18c588657021c2ef8351065506ee13682d92aee021c2ef835105c60f2c0dd832ba75238d49f141bb85c609b4abb83cb02f201ac1a881dd15e6508c0dd83cd005236840228131032a0cac39b920921ee342c1ae8b98879b09b4abb82e3079607740dd81790bbe01ac0e5934f053e0f346858d111a1a193422643cd91e62f940af91f517bd06ee5c38c77037632f21e5c06b06a205148d989e123ee2bcc6d095aa879307ac0dd438dac4e2eea16cc26d1b02139c6bc85dd071a30dc16c93f11af6081ca028353095a41446be844721fd0b661c68c3709ce35e42b0867f04da4abc6c095770c760b6425c934d07e6006c1e583cd0792063c33386550cd2495c28c91d5042a5b9a25cc4b904d90b666c0838d186e09b416c84b99382146c31842d9871a139c6bc856104da55dc9a682d907e70fccb228081205e1b2a16cc62b0c6e19fc31d83c920ea0b621c6c4e71af2158413695770c76195c3418c970d8618d416986cb09720e345dd44b98cfe09b495785dd27e215fc6a185fb0b8219c43378d290972451c89b841d22950e36abb8561005209b46c08351031e4d341e3851b0e7a07742bd92d30e42463c9dc838d1af51cf62ee887f0b011b2e1a8808103e63e92361c63b0cae1a0c2b083510d96050c37786c327e915862b08f130b825742377c1f103e64fd2365c65706a218ec36581f11b4259dc0ba46cb8c76195c34185dd0cfe1b2c7a58e750b823c4c0b596888d970d4400c86c381023e92341c351028a0b3c8f5855f2cee08cc9fa81f30ebe1652273cd8109ce2eec672826d03d61a0c1df8c971d620d4cb1b8d7c8d0707ac8c444e79b0230dc2738bba8c632cec67244e783d606ec67244ad86ce0d8463b43e784da021c1a8813f2366059c30e89c124310cee1368d6d168233fc03583511b6636e419d83e706a60d8462582cf067a36d41128df90f4e1d44a4e8bd287cf36e41368d6d00d636cc1a880870bbe36d4b83906309461d34b27839303ba447a19dccff168209b46b68db919560d6c0358db306a2021c2ef8db50bce0bc4112826f03ba58f2178c55328d6184460942ef85de0a3c3e142ef9c8e139c9a7408381060fbc239426d84da0f9c554426d85de09b4550820b154e2a5433f8a7d154a0bc452e9067140649dcb0042f184da2a842568aa484db0cec53e85db0c7a0bc455386a323d2292c54a867f020e09b48338a0315520bbc51a8aa508ee1cdc904957285e32aa417883e78bce2a92178ca7d0bb62aa41778a350c622a5455283e7143a4adc0a881dd0f9a161436d86330aba0bc455143e7952a29f455482ef146a1a0c1b38a4b06a619341f383ef275a4db4501468385de28d4554864d0c62209c552463185de28d43f287cf2d9d0cee177833b05ea2a9a19dc33b14b917de155953c86770bbc51a8a1d15520d8453e85db03764ecc0ee96a315450bc68f6967885df0bc4553863105e22a9c177833b15410bbe32c82f1154e0bbc53e8a950c7a176cb8d94ad0aba2aa42fb82a9140651a460481750ac207c443f8f128c632aa4551809f154917deafd8aa486775b6c50e42f186764cdc1788aa914ba17dc550462f83c20ae4853433b85e22a8431d82ef152a19fc53e833b0ce20c4c34a8a5d0bbe2a9450188e70bce2aa219dc62f05e22a8431885cf06762872318ca0305520bc455081e70572078484e462f85e22a8454a867f14fa419c52e8aa90bef2a942f384adac7a07ac50e42f1952a19fc1778a7d0bb62aa40838a5d2e360bc4181845d15464ecc1a98fb7143a0b3c19f84ad02963a74501445d8bb6195c31d867f27e252b42ae83ef1d7e18e40ba85f717150bc631d8a950cfe0bbc53e85db0d2a2aa40838a5d0cae16ec337867115464ecc1a98fb7059e0bc4a1a42ef943a) (ReplayFast.packedGroup 6 0x1140e6c0231bbe34445f282031979069e0f29566826316ec22e40d5808a2e62041c65106c217b4ac84045808a008c06a865d048209b403b832d192e1f3491494531775011602280d504da008c120807703ee05443e69229039a5c340af404581aa04c41368023048201dc32e94ad008a2f946a986650f9a48a4a298cbc808b03540a887d30d7a0b640228131047609b433f94ad0106113c01182410aba18f432c834f0f7e07f446e85b903ea16a41078da1034e168a0fec5e32c01020e011824104da490c2ae94ad0bb618f432c95770cfe020c9f381f5236e07245c581fd08da3cd475388dc85b309b4022867f02621574a5685db0c7a08ec32c95770046090403b858507de3afc15ac17503ae07ba11dc0d501f60b6415a8c570476375215ac0d5026209b40228023048201dc32e94ad05be0ad46018b751852175c62e42b5804603541b982b485bf0b6406a81431bbe4b4462c42d981aa03ec098802305b252b416f815f18b252c498742df826252b401180d50cba179c5f28d53261e317216ccdd50bce374215ac26d0046090403b8be5170e0d9c166815f0523089c0c1423b84da008c1208077196e0d9c06a92ed0fc6374497a847683ef3754b6d8be4839b008cb6d9453196d04c665480d5004658043da87cf0262544c6ed413181aa572401140d581aa2f8c06a8bbb04da0d3c022867f020e176c09880d50046057c0458bde826303541368023048201dc5c340d5808a19fc136834f0046090406a863d02620734351876500ee325a0e6c023048209b403b8cba826303540988ddd03770b9c011413184da011433f863d069e008c351876505ce35f206ac0d50261060e2f3832918261cec30783ca826309b46e88023048201dc1738cb681ab09b41a780450cfe03540838023048201dc65d917d1bb9035601181ed048209b406a807719763d446ee40d584da008c12080770d1603540988183004607b4b1382a92c3a300a0c1cc59004607b4ab9815d85521ef2098c02303da0c4c73381310e4e1e54967857107ba375c20f8d4e828709b4011824100ee32e2098c26d0046090403b834f25a60b6c3088cbd255632e206ac26d0046090403b868b03da1624457878f0f321e6c39580d502620b640ae81432446110c99b415daae6008a0a1c023198a300a098c02303da0c4c96995111805035601180d50626544462c40d584da008c0f6834f2682377a022c0d517a6008c120826d03ca36e402281311b6d01160118241028607846b6826d008a1f120a1cbd300460794136834f0482050c6db810700ee4e0474388cb03ee08ec059955882872f4c01181e5048209b46dc8131a63601dc65540d59ada008c13685db080236d46d98cab01170aa40f3961c808b1a8c2e08c40804706ec0228db7011609b406a833b00460d546d9404584da04c404596bd01aa0cec04385df00460d3cabb80450c421a24311861b028605749a78e47194a3d04a2c942303424d9a0aec0870bbe0d3c15a82b3075646ccaca813f02ba113cb844143810e177c1a7837d02860accb25844f02ba43b20a1cca507690116abb826d0262022cb5e867f01aa0cec04385df00460d3c8f182df030618cc31a8627167e47845f7934f056643ac1d4815d028601145e88566830709b4045833b01aa177c04381310cfe0d3c8f182df2aee5af417780230376060c05980b1089e12ac28188090cb21a7a0c1c26d01160cec06a85df010e04c433f834f23c60b7c0e6829103050b7e1d683af1e81060eabb85df069e060c8d987d1027e592a0c1d6bd0cfe06841cd83a90306326c87642918bbe0d3c8f1867f010e14448d9816707360ebc9918600839b55dc19d80d5011609b414886290c6e131c16f8e47039a592a16fc0d5067609b4ad4867f011647cc0e581cd2c964d3a148c51322ee14c2098c131011609b406a833b004606ec6db80fb1b6504c6045826d01aa0cec01181bb0262375407d8de0826355dc0dd808b06d203ec62d864d1bba0b7c65d8367071a0a4409892bf0e760f2e3f58826871b06ec13942df837609b40a28273052306ec62d957704da035419d808701160d3c8d9878902ce03cc380829107060acc9a78e47044a08c40ee8cbb17c60b7cb6843838da63abc1c14369811609b406a833b004606ec1a78dd318ae1904a86865f0f9a1f2c97a918f06d232dc0a291b301aa09b419d91af028a022c1a781a70e020a4428d921d06a60d0482882310da50a46045826d0342069c33f80d50676177c0dd85150a2e18848d3844f0a0e0ea41cd83af016a2724148934e86d319fc2ef834f06ce1f7c28d96d1257e0894098934f2366145431083a886772b3413681bb16a62d44320807715f207144a142d98d461714af841bb8376035404586a30c7609b41a78b410cfe1d945a5859f15f22d3c56682c71cae584a0ddc26d01aa022c7ce8023109236ca06ac08b165606ec61b8d6d0cfe09b41a780d50d464bfc6bc838d1af906ee6b6867f04da0d3c06a86a325fe35e46be85cf192e3d545dd40d59afe0cb43e6922901aa325c5dd80ff25a503566b6826d2d7a03ec61b8d790086077495b8bba811709b406a81bb1afe35b416c832d0f96463c0458eb11b020d4c6be8641104d022e0dd8c9701aa06ec196808b0f990cb66bf89b70cc90cae0b3822529a9022e9148d7f17764b4c0ee80430115)))) (q (q (ReplayFast.packedGroup 6 0xf9e351806b2b0a2b745fd82e71859053ea11814e838b109466b8bad085630ac0e28d570b9e322c163802307ce0fcc58f41c59ab219045d68401191607144d5440188561004615443b8f02023a215c42b175a0b144d5842f9fe6023a215c42519ae35641b38c8b068e29c46a68427835609b2212c425185635641568d9f1aa910962138a71084a008c350863b059e1a046a28d2b1d625c949fc4427884a10046ab4425991635546ac841f811e04d615681348803356432086610f96463c1678a7108020d4c4138d548803597c6a243f39ab21a941a68bad062626ac047864b2d024aac6aa43e7975a35641f3843b1aad0f9e6ac83e706a60d9c6158f4714e10f9e5d68a7103561d021e8c6550b764a542c1417786ce0a4205dc3e5266500ce0f68553058e089c969947f27761c9c39080330e3a1e8c960943b049a17542ec8e2301760a1c242817725390f36aee81b08797486c72d4117a476016cb18811687830aa40f287bd2b190ebe0f582ad0446399438343ad83d60a9c7338da2875308149ed43918bda562a05ed6230c11001605e800487034aec26b43699a5e320c58b82e717490d56a468a1283732e7c3ab84a31f35066e4aa81b912c63b5c0cd895d06aa0da448c41b992ca008c31d86a10722254c1c0895d07ba24644ac90930cfe253cb9281b912690e064b280230722254ca1e89570702257c2f683fd075225641e883ad0ce617ec8b743ad92a6255c1e8895f07fa25942f685fb227d0ea64ab839112a60e044af83fd12ca17b42ed8a230bf645c21c8c96512ae192ca3c8ca317ea257c28d839112ba17041cdc8851c790e467a18964871b1a041a594cb00ed0e064ad89550b7651e43f985db06065a8c102813112b103862dd80e08373057c2f38dce833719740af819b0aa625940dc945f069a07749c785df01cd0df6280802286ef51e4011419b92ca258c4a8815f0aa62b940dc81510f9a1f2c36d918f0bce066a0dcc9630c8206e449a437386924a021b4c65d00d624d4154941d0946256c33287d30d7a58042f18509173e0e021aac9550bb652b41f4895f0c860d543d4815e86ab0fa42ed8bc7067712c49b98474829b0534746432daade1602195c2cf212d0c1687d904106b6109217ec6492b210bbeabf90b285bf17d430542d986f24e8a150cf272a7d09fe92d8b5b03ca2fb20b6cdf702d909d60a285e71bf20c641128447208a47aa0a1c5e70bbe050a136d23b206908ee1a3823106ee0d02107c5db0cfe18f40358077234a0bd40fec2cf27f23ac20fbc5e727e507361038000837354840af419ba5da23e42ea8353129e089417e419986a2021c195906482e717b451c41718f8a46e2024c5dd27e25a8c2728049268904d61ad85e70c965642074c3612b2102562139240806b0ae40f080e9006a0aa404a403581d200d405b81e105721c8c56182ad012903a685c82ad01d200d40f5813481d300d405b82b902e203a415c831f0886443a074c2b90b9603a20b8c31f1bee13dc886413583ce2b2201ac2b901ea04d42e185cb0b12078418f8415087a05f4219803482db25140f2895c806b4274883910b221200d4182413581ea0ae4074c31f221d038e22185ca816f4ddc0f085730572025618f909c80f301a4036929905362152027c0a5051e5bfa001c3392abd000686e800300023a42001c0031fe21354868402f891e10aa006c5a508dd000e945800183fa000c86d80cd20f6034486b847d001a02dc03084a90ede1db43b986c50df209fc03a8001005e05cc84a8137219a0a8403c4005901a49a2001c00521a2000c066907b01c6034486b80b7019e03148668f7f24d21b2437c860521be5b34867839103350016002925321b100160028003019a41ec07180d121ae066437d8745009e02541e38f0d21a5013e06890d7000a033483d800301c6066437a86c5009d038e0b8816f219e03a481c4095818a3dfc001862b0c6e028474f8ea1005e00b484a8ff101c65932002c0cd20f6000c31a862b01463a7c750812b1ec240e2001c0d121ae000c86980cf219a181486f809521b9000e06890d708f6033483d80c51efe000c86c800d01463c343b8876f24ca1b147348ff1009e00141ff84dd0371013e06281f71efd000e02781cd21a603147bf80cd20f6034486b847b001a02dc37584a90ede49f49d386c503ee1204734800321aa3fc4287932920da05b409a41f7816e01d20e6c04f014e3a7c75090dd085e167471c404fa1b607dc86980c51efe0734030804f01a2435c23e800d016e083c0b981ba841f034486b847d019e433413a90cb041e1dbc36280b7014a4e6484a8ed1048201e20fbd0db047643540fb826c8477034486b847d041e1dbc9d3823a84db033c866423b81a2435c1e0847921a1083e00680d121ae02dc25441fd818a3dfa0fbc0d121ae181486f859921b90736066907a83771db4254400da1ba06ec20a800d21be034486b80cf0c0a43320ddc41501a2435c86984172c6243420dcc1b92071060e7178e2d0d29050e2a980872e0e128c27140d5a4863aec2644045854e12f43044023808a008c120826d00ee07341368023048201dc02280d518ee050c15385e70c1212f45c340d5830607dc0dd80d48307008c0c1835b03eb549c0af418380460a9c136824100ee008c11381f50bce0d6c0c186112b2107de0228d0c83eb) (q (ReplayFast.packedGroup 6 0x234c92e8a2e82f7488c3518679037205ec15e82df8c4a4c3215ecc5711a628da0bdc41502f506e60d281af0d46471c4489223057a1704162820701fa00040dc834d08964efc5ab42bd8d4619e431391c7244622440d282070b8a00043c1942128561b3c2c241a58046234c35191c7112206942e08ab7151a29cc2fd8ab309da4d520d2c8d3034a1a8c33c863f1122488c15e8a810dd228e45468ab3140e590215ec8911555069644881a5144106be0d78891034a24b20dcc78328560ed20d7c023035e234cb9c41af835e1a8c33c81b9057a066c278810d039a3bf482742bd8046234c0d786a30cf2471c3128891244618ec07c8207000239043c19421042a50ac00c83b30d9e0ed43be8c63125e0b7cba241b98046234c0dc80f9124906e601188d3143105ee44886a302f6471a0d7d223034a06bc07c891a835f488c50781a591a6008a0a6c1e5166d052e16783a71875007601182bd09d6007432e893f139a19040a887cb231e179c41381b906a60bd42358eb111f24b920a4c5db006f0fa419d401d803a2a2400e84f7124d00764d284ef003a2a2c54984cf151d0076011867f029200dc00e8017004a131c0a58a83150e179c31e94170aba4ccc8db85dd145e12b44fe414b8cfe12c4a568f71121248f4b8f8a59055a2f6473d8a8e806f0524011814b12c212c4228806f1ee200dc91e80291df607c48ed414b904606945438a8302961574a0b4149804613ac1f4849115062a1c2bd85770bce0524411814ba3525c344fe414987d212442bd857d098e1ab40a5814928ce146c847814d2972151c8d081ae8a570b740af451f855a2662281c2a92c0d13ce11b829a89cf4b3c0af444986062bca1fdc6551e150f160118155931a00440aa9479130e0f147678967040e0fec2e089850a06225a1fdc01102aa0f14767896728f2261c28086a10c7619d4312819b058a03f49df89372e3a26121e2c01102aa51e44c383c5130a15440cd897b131a17b4a1882ad281d0f1600882c98a021a842e086750062471a0aac0110d4218ec0cd897f1312260c0aa85db123a01444bd82c9066224da164c98d0bce01120aac19b12fe262404e898502aa4d840f68799123a15644bd81f7869e4f820aac35d0023262c00883fb1309004627387cb231e1f4c35e87cd0db626044c6898b0fea00440aa89890bce566c78c95fb0ba6147428f86070186156c6ce41559312139c3e986bd02aa2632008c4e70fa61af44c68011131205562f396008023111c00884e7126e05544c485dd0c7a1f2c8c787cd0db626344c587f92b3656e428d8983130e144c8ee86290c6e131c37741559316066c22384e70f96463c3e986bd0f9a26044c686410fea26242f3959b2bf6174428d851d0a3e181c4c180c31b3a144c16487a48023139c3e5918f0fa61af43e686db1302262c4c686410fee1fd404e84f31312566c41386b903ee1e4c28f84a704f21b5c36c871502aa14ac2248011078a58a415493068a571fdc27387d30d7a02744c486b9131a1f2c8c7898b0c82209c4c084f30f2609e4acd851f0fea07dc25386d70e2a179c3e686db0ba63c642ad9601260d139e4c6815113150feeb6d819a86bb0d741e3c5df022d0d766fb809d06ba0f742b8435d9bee1e6439592d3126e1a8431d893d2126245a196d6db0389027604e89ae81db0124b51409d81da25ac1ae809d127658043d992292ae6066a076c35d013a24ec27396010f661e44b6f81c501da26b479f898f097a066a076c09d127658043dd874f0f661b6c2738cc52b7225f411285cf059e263cad28353067a0d2c490409d89ce0274351834d01da0d7419683131e7e17ec77b92fe865b0cb41aec5e713650cb61ae832d13650d764b5809d01da139c3f2878d299e05ac4d6432d92d6027407685dd09ce138c78a897c82d7012424040ed8336139c0e2949d03d61e6439592d312fa173c1ae896a813b263c04e81c50a5626ca04ec09d06a2248204ec09d09ce16ec4d6898f055a179430487b30db64d44223871306a601542ee83f2813b263c156809d135a179430487b30f22066ca4e807f038902764c7809d0bc614c44c780ed062a26cc0cd84e7090207742ee855d065a3c4c1568803120e25f4aa1816b134d03b627386550cee19ec3508504813b139c32a82ad0c76200c4d985e70a8216c4a4b83fb013a14ac0e285dd1e2612049f8832d03ba066c1e38029179e241c076896b12fa0b3c9ce83492822498c888452b8bce14aa2a0c9b30bce1574298c1c50a5758f4281c1eb03350f462ae83d089cf24844d888010ffe26cc0a885e72bf61f4c3eb919328ce0a7c13c86bd0e9e0d4c0bf86071352030c23e8e591bf64f044c744e5855a57ea271c3672b990e6e2e0839b194512e631386e4895b191c9b641338cfe04ca255c65b23b9123ea10920288ab1a9422a44858aca22da240c55d254511e6340867f237a5682212c8c5084911de31e923888b71a4c36a403980724f221d3c3a72831063e995818e821f194c087445581461b8a226c34b0d02424c77f81c4870b0e14102c67f0a56116a024c5bb040a0c0c0249242885733741558b24884b03043a9440180d6010a083c34f020d0f9e6188c23038a28b40358add03ca176c1f38c0f25062fec340834b05ea30bc1f9d4cb00450f9e0358add03ca176c31e83e7185e4c6c0118e0117f5) (ReplayFast.packedGroup 6 0x38ec75e87c70b9a3b121cfc6a100ce0184032839f1ca64b247038ebd258a3bc42e6854a873f11a41cf40cb8d420564b52842301950e7e24d834b073e218441b885b00c601840328ed90e2e4b048d88878873f019c0308065095e03e41cf883f1112228476c87170f363c6444c44af80c201943fe87f10fee512439c871d1db1126e35094cb10ce12bc25b87f1100a3bfc24d44b781f20e7c41f888d1dfe12da24dc49b096f018403280f92af60e7c44a44af8d4218ec0308065095e06542678eff212622b425b884a899f018403288a5108612de76c93ef260512be19084af1dfe424c25b4469804611a40068501084e133a099d4d7026514c631d8e132e4a019c03288b911a2472c46a44cf804611a40a984cf1022419c410415382a6394a267c00d0a02133c2138812899f003428084cf084e1fba24dc80b0936201a267c06100ca03e4abd80f9073e133c40b882510421a041a3925c899f00342808427869e109a25bd37d11d112be446937d119111a6417890f10ea11a41a9806700ca12bc4818ecd0f561ceca24889f06ea2454443864d28d912be25780230d4a0cc447744af90a6243c43a806100ca0794257871704a112be03380650f3612b678c8914893701840328ecd1e4650ea234c8750046019448a8469113e1a0424d971f120607ac752890e893711a444f80231cb20a7c030806510a607942cb82c32cbe23ba234d4490e721e8c225c065122a019c78c890e885b512443a439f9e3a51221bdc5690cba00d219dce291c42181471842bd86f622020d6c0292b565b720bdce251c4e1a520a6c1c9205500360068022820b10cc9ff400d801a1a8c8cf4039896a0cfa006c33b02f61a8c082854d096e488c0a682bd28f200349b9803918fa57940d68a7f03d6285a19dc6a3020a153425b93b518fa1aba0bdc6a3020a10b42a641058d4604149da88850d5d04160bd839f020a06ac44286a32446053415e9479001a14c40d6417b82f651e4351833a873f1a8c01c41058d4651e4082817b06770cec20984af234105ee00d91cc820b4dcca3c8105244605ec24786a303560eac0a682bd001a221422581ad0bf62dbc086839f125a4234103903c8897488c006814d035a07ac53f439f9fa6086c7e8417b8356488c351814d057a51e40f0817b035b3fac277892d26ca081ca13417b87c613c40bd400d829a04143519223035a066c1cf8023095a0af422581bd276a0e6c8cf9479194612c41d5800d0bf65a3c2fe849b1fd604a4846903688971a8c01c802287c75d140f39364873f008c7ce85df069a1a8c374839f299506b63518023035a3e743749067073f19d40be81050d4646842a692610a660e7c24b8054835b488c351814d00460af425684b90896133ca3c8bf5194612c40d685fd08d25a3c721801b07c6440a234c10108d23faa267c19d099d151e72883c4899f008c35194070a99112e011844b03ed12e6011839b8736176c08b42bd8e6a0af2256c1e107361f1224dcfef11864292234d36509de589c975433b8936390c2df87ae85bf04049b992fb20690af6b598548837b4dccaf2417b83c23f647f7810d1c8905360de82bd03d612b40a686a30caa19d42df808f0b7606e491182df03c258c40ce817b1462103cba242df829a1a8c32a86750b7e0f1c91181b9037a0af46b3962714610af60a686a30caa19d42dd81b9151506f60dc8a18829b06e4546814d176e488c0dc81bd14623a0c54541bd8372488c0de8a19151a28c407e89fe837b1a8c23485c105be19d20a6c4690d4605342e084b90ce905360a681e1069a177c01d9443278d05369b981b9020a488c2a38559020205341d582bd06763694496922f037905360dc81010a8e488c2ac814d024206e419d89c7125a133a2accb7117962b24a148bc88a8f04142349373069a177c13883ab1946008a15ecb39057a2b222a0c1e7177914c60cd81eb1371142e02696ba89ef0d9c79044ef923603e450744cf9fba3fbc0958fce88d311a40dc892488d3023c23581b9244611a451882072c62016c8cb8121033a02940668217201e04b4094903088d311ac9118469011e58c402d8613033a029410b84cf040e310a267cff71ff210747fa446988d2023a256c1b9020111a6b189197033a481c234446b83722a32225c1ab1945103e16283c0829b07ac0a6415d83ca0574170433b857a03f462287c1189106e69b981b90356008a15ecae11d062cda0dcc34f206906be138850b04cd06969b98c7d04e1041608286a3238e488c0dc81a516ee17043518023240e471a0d2c1050372008c469922316fa06942f686a3035e19e431f8629112218ec3e0920f29362afc28d8b730d360d34a0d950306a6040480686ce837306944489223039a085410b80192d3505ee7f48fef083a3fb2082c6a3020a5d5c8e34105a44606e40828c5d11a628fa082c1b9034a06bc35186790c4e22448e39223067615a42e083e7089605ec1fe82bd0d260d3c2c281052486103c804444b8d460cec0d285ed037206bc33c92231866189c31286a30bb616140ee83a7261a2b821d3c9932c010cee0dc9223034a0e9c2f681af08960b8439386bd2c020cec573444ba44606e422543a7837206940d786a324460e9c9a0844b867639121d3c34d1c8a3aaa19dc6a30cf2189491190670046234c51742bd8d4619e431292230046))) (q (ReplayFast.packedGroup 6 0x4e5c0024099a4de010a04bc34f015e0de409e82d902c60594905927f268d018655c85e7157900ce01189bd00060264030899f13da066c40789310196252c04b89e301ee093c019409780c2267c498834f0d4a18f42ed809681ef066c030899f013224c4065894b13da278c88e824f05c20f1492a87270e420b1c38e92c1049a155419440cb83560d3c3528e470bbe466c0438e4f11ea0acc75b876b11d5026e04395e4813326f4030899f013224c41a681ab04c9026604c81e0806700cc1e2409983ba01844cf809901e603dc393872124121c7496081330022032c4a5893105da026a099c63d00c2267c3528133069a177404b413383360b1c4f68061133e252c1269575053e0d4c72c893081ef07740cd80930336026431e81dd00c2267c07b85790afa15d4a87897711fe072cb5540f78d0201844cf91a5231902660ee819b292601844cf8099069a177431e8061133e1a9404b40cb80c2468c4cf409980c2267c04c80110d020d1c92e89bc813701844cf87e50e3627b41288253044a0a7c47f8e5912ee27c41a995c48133252c38d89ed03ba268204bd1e313ad024e96983c480c3275c03089f080cf03cc0cc40619262019c4f180610022272c32589ed069609d43d187e72bc2024c41340679262018400880671379024e441897680cf01ac4a589ed255a0aac4e58d9f0c9625dc032c8832b21018e0da917a80c30d6c0cd82c728f6252c4de86c71261017e270808e809b0134110400380be235403380610005017e033800300be01860498ecc80bf244c47b800300be018c03281510f9a4bd48d8889900c21c6476c884f069220a404b88ec80cf000c0338901122605443e680cb11aa019e001806701271e9c3e7800a80cf000c02f806700c2019404989050bb2183c30a86610f9a1c649148ed910ae21e416d81dd080220ca02fc00300be198400186410c8a239202fc05f01321f3407b8133000603ec48080f701365c7c0114133869a000c07d86db00ce019478c890502661a9447e413381364bfa065c8ed25ea000c065820f105103de00180fb0f9a4bd409f884b107603dc0218837289220fc408820f108d03de3e6922903ba543c41b40998f9a1b6c02f80991d9a03dc09996bd11d904ce3e680990db63b3497a80ca81ef017c04c88132db6000a065c0cb02bd026e099815281331f3404d80990f9a026c0af40998f9a026431e80f7068e04fca1c88f7283623b209fc7cd0e3201840328ef881ef4bd4065d4491131026e97a809310f25124450837510663ac4478409992022414049c00300ce0194a2d815080bf019c032805f0f9a1b6c45a8f191161017e00186610c8a229a005c01d0cc9000e005800300c20194408881300be0794125871b24120b8407c87ee80bf000c234881b00160a9c408400b8016000c419400b80be024c03380651e321eac39d800300c6002c8d88816801711a40054093800620a202fc00300be20a403380651e32179c1a2405f80be11a4452405f80be000c0a983490bbe0fca02fc82f0007017c38b879b0006112a02fc00300be214c234890b1165017e001806300c20194049809b028a2454487805f1ed20bfc5ae85e71edd017e001809308d2026c48780990f461f9c011891501ee22cc02f808100f63e3428d85270a52395405a88870462551a04dc00311dd0266001806700ca12b204bc08700be051490291e505fe2fa40d1844f13d5024e001889f085a1ce43d188d700d6240c766890e8007000c011402f8d0218e419f937f01de1322005c88928922182001c63b08d2018c03380650d420e7c1a881332e4a532c0018263001641c40ad81591ffa116406591010a9a10dc26990fc801704cc31d86a12e4a002cb0195ff0a8a140491d400b8c761a84099972529e20d44a65826300c601942af800b0a1e14a408f902d20de0194031923b0a0241cc26e88c680171a84099863b2e4a002c0ac849b03fd002e35085490a96140423140038c761a8409997251c260184032800317d209eca788a91001605142878f931cba3d6427088a711be223c47288e306b6179c178400b84f653c454886a100c20194b0195692bfe3e247c78545082e140445c400382661a841fc813f05fe019c03083510266532c12f8f7904b23e6431d86a12e4a3f040058fc30a921514b6381a32c7e3f1c0178fb509b2086c7c181d1000608a47d6402f80ce01840178fc480170184033813f06a204cca65825f1ef209647cc86a100163ed4033806104363e0c0e18fc480170bfc0c6806100ce3f0410d8f8328b2050400584230a9a0344b34400b85fe024c04d80970132019c03081570a762ec40038fbf1ebe106c094800a827f0d4409994cb04be09640318061027e3dac0b28f65047e516410d8f66893757fca7a84c50a291166350813307f108fe0d481a302661a8411886d3251207fa09fc1330c761a84b92813f028a580caff81ff87f2151209fc1ff027e14442878f071cba18ec35081332e4a2d74a2c8e13047e540c1fcc5010a6108fea7880612b3e115c1eb94e907f208fc46384591eae3d8a22cc06109b613847dc8fb31f7a3eac28094150d2e0f74482423f9f0a3f342c58fba83ff52d4a6b92348267019c03080650d0219fc72981ff1c0e04cc70a41ff9ca6148c33f8681010e4b140ff8003047e0154059845883ff394c0ff806700ca) (q (ReplayFast.packedGroup 6 0x15742c283ef00f218f432c867f0569026605d800b0f9a48a4969807905c20b6c30a82b70bb61f4c35e86db0af61cfc52995d30bce128cafc85d280f3097c12b855d013201e4a5680bb0cb209ec34082cf23be09f49218ebb09920b643d6814514ad0b6605d825f0aba026403c8659295a095c13d827d0696295a13ec2cf06ea0d1c1e6427b80161f34914801183ba4b4c972800b0f9a48a40ee92d30cba0b6c00886112a69097e32c85dd0955095e03c838f1d4505663e292b48177008c05d835304ae16f44b4825f0176095c2de896906a60564035815f28e2289a0acc0bb06a6095c2de896902b2176c31e800b0fae1d3c13d41598cfe057ca38815884f7057ca388ad72b4a289c8d28ba284af02ec2ae86590cba046412b896904f61124ac482f30a12452213dc0bb04ae25a41a9825f82be51c45e1425781760d4c2ae8659295a01e417985b10bc6464c5e140bb84ae2f0c12b800b01761f4c35e815f0bce580456340bb8176095c5dc40bb8aba07cc12b863d0cb2002c3eb874f0cfe0994b8f80bb10c621743fd887a817719fcb8f804303e215740f985dd0c7a19640ba93e7017625a45c1815f17864e145c9425784ae097c035855d03e618f432c8815181205d433f971f0cb21974106831f061109961679719275a009c0ba425f84ae52b44b4825f059e597c51389f305521e4c0af425f84ae19fc2ed863d00161f5c3a7825f15ae2b044f991a50ff62b0a12fd4ad04ae19fc2ed865d0c7a002c3e986bd2c02057c0eb85e7144e2e3c15491a5044e0ae418f90f284b713940af4257943601ac0ac815f2bf60a7c72c813c83e707cca34804282ab008c96982e101f205520b1c1ab069e46940b185230b510946352811d04a206ac1a795711ae50946b868a9a849b0b9c52840038006142a125c0031bf509260018324848f000cb21424580064ec211fc0030db108be0018dfc8123000c36b40798b7a52b42ae863d0cb208bc12284852b5a08fc10f945123ba1ee4b6c83e5113601e49a693e708b6024485a8a0a847f15742de823f048b10c421485bd10a208bc12294ad0b56101c77a855d0c7a1964aeb803b11b24f9ca274245845e16f432c94130b7a15742d894ad29e210a42de94ad0aba5aa42bf889b0d1645041688d8c845f08bc2ae80990b7a08fe06d95ac845f16f400e84312291070632c855d0381088615482ad1629070616786810c7a513a02ec0db0b96017402197570b6501d650095a514b501762e582450cb254649bb82b900ba1964a8c820103820d4c03a8ba107261d2c38482208383166c32c91112aa60d2c030405d85724ddc0e08b13059e19649bb830906a60e4c3a5870900ba0774111405da6ee0b3c15c8ec9006a18f48ef805d0b662cc202ec65907da01720e0cb67221e166c88885e716c501d69bb82b900ea079406d909c80eb4ddc15c81c100ea16242e4910e80eb000416786190cb201d418441c180024ddc15c82cf05c60c8469281e5213a443c2e485890cb20c24123827d26f6070437e92a5045e179c11f9110848f4274879931504b60ce46d08a6480eb0d4c0f283930e9248a43a686bd0e320b8c8c1825305c24dec01686fd0d8a18342538074848b2ecc59286592a320ae428181e5213a09142dd8cdd048e33cc6b142478e2644441a9866d2869091615c8503221d08fe74d832684530f745d2421f85a21a2cb5141ff8ce6481a0e8c6610f9a48a49698a4883875b6c6de414f829e541a0dac199243e453a0d1c2252a81056e6dd94791b6504fe1be800c827b0aa41568b08823b04fc6e6815b027a352c08e8dc10b82008c2228d7682b704fc6e6813d06fa352a0acc15b027e373432b813d1a9617040a9d673004504fe5ee8153027e07945a44153aa9e19843e6922905c203e44ec413fadb637040d18d76827b05646e6813f027a370209fc1591b9a04fc33287cd2452054c0da81dd2a1e2f720dac15302b2373409f86650f9a48a40218bdd2ae606d20a9ca9f02b237340a980430386371c09f86650fa61af40358b49254e58020a9cbdd0386371c62a81591b9a04fc33287cd245207749698cb502a623fc1af8dca82a705646e6813f0cca1f4c38581dd02a6088a0e1cc5517ba276432c81591b9a04fc33287d30e161f3491481c303ba088c969821f196a08041568d0906ea0d1c0d841c382b2373409f86650f9a105402185b307b203e435a91ff2b7506d65a481a380d62a7a0acc1a302b2070c0da8f3f17ba315416281d10bba0f045a441d1882a070c0da81a302b23cfc07641c382b2068c2dd841505a21a2c90b41b582b2068c5ee89d9027e0c5407c8d9b098606d424085dd03ba4fc41ec8380836b05640d185bb082a0adc6bb41a39b82276409f8bdd031b07ac2b7415b823a37020acc1591b82371c20a85c502b6370499b8d09075e2f720adcc551d062f720accdb9073635da0abc34b2995054e1568d08827f13b46cd411d823a373409ed6db17b904765ee811d03d604fc01184d528f23aac6e3411d9a960f7409e81dd03da2d2454f8d770bbe18ec1a890651c8e08946dc86a12996424c6e59459023a472a09ec63b1ca204f209fc63b244204f665a8023153e35dc3509092826704cc12382491d6504ce74282451d1103de7c38257048e4272065c3cf07ae16e2002d3ff00b603448a2923b1f4e44f423d9631226a) (ReplayFast.packedGroup 6 0x18f42ed806b02961a941a781ab00a255c46a3414b82a2140cafd8b231072336a061c09714f229d40a887d30d7a57ec2f3919328ce09e4ae9847d0186207412481ba828328540af81410d4a0d3c0d59571176905060a08ac502be0bd45c882ab1c9600445d7414180d62e9205bd1d9032a0d6c4e74097976634c453b814119220d2c04b8cdd1ac6052c0e280b71a9205148d791e51abe03cc0ca82750f4e1eac904874f25c20e544418c2e816f052c04b80b6829729dc0a08c911ac6025c66e806b085635240478d5f0c96367c2f38065185d05066b18a77012e33741ad86c72a4e2c92081c7a70fca54546fc409794ee008c5d9809719221a946af82e7164a03241988d4881930b1c7a981c4812f025c61780c91ac619341a986810d4a2ecc0818b25255e07140f596371abd040e04b8c2f03560d3c5d983b100e205940a28d48819317e418d809783561a9404b8681069e230416788ff06ea541c6af8e590282358c2f380c902d2040c00c814b03de4abc2e5825900123cc48d241f3892e18720f8c35103bd07be1a4833d08aa27aa0ebc2b9213907063df96e08363142417b40f79f0e03dc2868f968347508c073418f802217220bac3e716d90556914874912d903ae6b281551b4a03ac0358a8c82ab055430c96db179505565e580eb1aca177c6d68155194e0226340808882ab11ac67b80eb06b61b1c54640eb96722f2c0f280ea81df1704b3940eb88d633dc15382230e1a1eec3048e7b1b51035636d8d712b3235da009c55d059e1a042dd863d0cb20354ad685b1093a47bc00996ec81ab1574aa182cf0d0218f432c82f30de25774077869301d64fc205dc6070123030c23e80908133526c93c408986920fca03cc5bb0caa148203ac6a10045017600882f4808348a45248a0128a6286a009c5b1267e3d82008c65900161f34914863d0aba02ec0088681059e18e40aa82410026010c0ee82e101e60354020834b028a3684797404195065c3454340138cb200440aa8241013201e415c85db003a1a0431e855d059e18e4020858509120fbc02e81ef0026131c0ba929f250e063c03485351f21004e12082cf00161f5c3a7972b099203bc8f5801306960d4c03a405d8176055400587cd0e32068a020c0790022055412082b700ba176c340863d0aba1964167863924863aec95c857b0992083c044817500822024239844f0a2206c444d82950b7106c63408659054254fc17983ec82ab00bc0d8815481131a0432c8019041a072c1f6808908ea11cc2468511054106c603c82b70cb2004404c865d063e01720aac02f01761964008809900161f5c3a787cd2452010c0ee8b0505c203cc4fe8e6b1651017632e805d0381026613e9518805f19642ae81f300225c6431e82cf02aa05d41a485dd0d02002c3eb874f013201ac011925d03ae06c4b8c83490d020b3c31c802f27360c0419580ef262e08ac23941d780d60b3c340863d0c72002c3eb874f08ee03bc9ce81b186a64b8c52d415583e23fea04cc0990086036c02193170cb215740f980112e3218f416781f102ea0d2453d81b10cb20b3c0ba86810c720ce40b394d323a5026632c855d00220b3c31e868103e6010c0f880790c720d0c07783d30132029c19340998692551c32c85ff01b616e2008c01d0176002c3e6922902aa4b4c0f28099002201ac03c80bb00161f340aa85db0aba48a496981dd0b0a008c12f81d71c3217cc42041d780161f3405d8099002205542ed855d24524b4c0ee85850046097c035825703ae19fc59a425fa4524b6c07992f5069e4974af281ab08ca3f2c4e7425781320044035815503ae19fc5a48b09026a2d120ebc0110bb6157405d800b0f9a48a40aa92d303ba161475f809900f201ac1f7863d0cb21f5c3a781d70ff60ad458441d78022176c2ae80bb00161f34914815525a607742c28ebf013201e403583ef0c7a19640eb81ef02ea2d220aac0110bb615740aa81dd0b0a0f6403c80bb013201ac31e800b0fae1d3c3e687770046095c57b8af515e220f433f84c3234a2c0426b8aef01f2582497193c1094e12941b283630495095e0aa81e50175055605d800b0f9a48a40aa40118176002c3e692290022010a04cc0bb00161f349148099008607749698a44813301e405d800b0fae1d3c32e809904ae35440f2846700fa43ec18292e280fb01f4b8f425784be20d400580790176097c12b827b0f9a48a496d80f90fae1d3c533883114f24b8c15693c12c120d641ab925f094e11fc125425f8016176c3e986bd04be20ac2c9928684bf02640ee800b04ae1f5c3a7825f04f7176c2ae809903ba16141f780790c7a02ec16382ed1d7e008c16c971f04f62a22176c67f00fa0f0450042d98bb6157404c81dd0b0a3afc01180bb058e0fbc03c863d2e3e09ec500922b14d909ee32c82b484bf097c3fd8a5a84bf176c2ae858507de18f475f80bb00161f3491492db0cb205d40f782252422523212bc5db0aba02640ee858507b202ec5238a490986079433f80230d6a27dcb8f873f14a6139452040998176002c3e6922925a619642ae809903e60b6c161863d04ae07c440c81751491095e04c855d03e602ec00587cd24524b4c31e8a4900161f3491492d30cb21b6c16d82e10c2a0b0c40c817503de1cfc112962914a5026605d800b0f9a48a496982db0586026452488190bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x5274647414b81da052c03a810f025e4a0a0a5c8a3021e0b1c076809700ea052c0978157011e192c66a8cd108ba0714ac08cda82af03b408780970b7607147aa8cda8297027408782c7064208f42178c0e825f030c04b81dd03d65a8c0e240ed80ea013466c80ed06b6323402680970186008c02f8a7281db013466c810f0046030c04b809d01f229cc02f8c8d07c2013404b80c30046017c6468d2d0d8e2c841138d5a81c30d8416282dd24521d2405f839480eb01346ae80750186025c076810f01c203e404e40e1838a03840874075821e013403a8d5d0046025c04e86a105a2071407c80e19cee154c6b04075809a357404780970626043c0708cdf038a025c01186a10c7634cc53c811d212619fc649972500ea2c9a070c0970046027408786a101865a8c9f880e103ba0f6427580f909860e02087c0c3022e2e92084c0f30369041e0e28ead0a0618ba05fc3610e5e1d243f191f9257a043c1c98e5529860a1405f851d0495031e2fd90f0809b013406380970d46030c31d811d00a229e2063c04d018e352c06180970cfe008ca65835114f1031e0268cdf009a2ed45938d61097a3ad203ac2031ac1017e3408156809b013402f80c3012e2b1403a94df0cfe2ea203ac04d00ea2db402f8ac5172217b49d982ad018e02261a482cf2bea057a03ac075038a01342f68f21036e483c1b6878d0f6a182430382af08fa12a43b68865049101d627b804d00be025c5628b81020e1a047098baa809b013427b805f0186025c03a8af10d0227ec1a594cb163901d602680c3012e022403a41078186025c78a945714a901d652182e30186025c7418f21038a0d4c11e806b040a537a026c04d00be01d45788add025e2c0c4fd80c3012e0424083412f80be013403a8f4d15e104262f68589012e1a1c9ac8b1d00c63d1c581407580ea03661a893e080eb04049de85ed0b12025c2fd8075205219cc8084075811e02742f685890bf613c481340638bda1924031404d80be030c04b863b1e2a013458180751dc901362f6805f0c92025c9d982ad0c120d4c1b283630f661ed43d887bb0f2248a437387090f1a463c3a794f7009a4ee49e081750cae0b3c06c82dd0c2a4fb42c7848704020c4404e8109032e04bc26c824681b34ef41908fc927c1017e2f680d9008a030c04b814b1e2a03642f6805f181e0b3cb0087b30f621c648c7954128ca08941a9833d069629520a5c0d900be052c2f680970f82580415481e502ea1ecc3da87b124521c248c7945305b6531ca328c6f058608041a99524829703642f6804481b303642f6805f0c92025c5b68b8102822e44189814b28ca0d4c01185f91429052e7ca87e682830aacb1040d98d02030c04b802329960d2c50a405f8c92081c2f696010f6a1ec4398878d231e4e1c2c893b90c2a017c17540c382820364061868b012e18ec2268a14828303645d240c381b2030c5c88b8102be107c5da40d981b207142ed80c319a20504349868b0d0a03640e292ff012e176c6978b171176179c1558d9f02ea0da416795f51a5a004c168414181b207142ed8d3281b303640a08b270186337c1558e6705761d243d993030726461c143847f0849050606c80c30d26050458181ed19b6179cb0a92cf058618441638751020631ba0a0c0d9075a2c8c2f3814080c70d6c0318b1a82833ab4b1e40d98bbe34cc2ef80c319a24cbc69740c986c20e5a061c0c30192177c69740c9818603640648141038a30b459180fd058a55cc6ad87210e5a027404b808f0092043432986f307a1050606480c301b2025c0f58141185a2c8c6b08e672a220aa43e083b10e0e1ecc3938d5b00e20874b00860d0f2a08042f184a3286215c42a783d929d21efc23741418ad21782064c15f0187052c19081410bce2ed406185dd019105060a580d90376022c7aa8ac516da177c0a041bb813a052c19080d90d261a2c34281c502ea4bfc06184e306ce1f94398843a8297052c0dd86930d161a1497f80d9176a30c42078b268377052c06c81c5176a589c618414b81b2052c0ba864d038a176c349868b0d0a4bfc2f381bb158a2e04b0087b1231e577c34d851b06a629a42ed86930d161a1497f92c300ee152c74583b88377052c0e285db0d261a2c34292ff01b205d40dd92292ae62c5a0ddc0d9029605d432681c50d261a2c34292ff0bce1ecc3f196010c121a6c578829f06a60ee496189fa8297179c06c814b16da52743c887b32c022b742ef8c22829705042f385df1d5a4b3c3c887b32c02589c5624141ac4e2e9206cc0d90bba071404b85df266e173c189800d14d20504a008f448283353c6448f551755036604b85cf01b2176c1b440d981b2025c189800d0d261a2c0e281e11d5a023c0a083b5076e4e3406986d11cc20bbc85b414186a61a2c325963702be2c8c73382a90f661f8c84e860d0d3a39bc251851b0a96353a06cc0970b9e030e6b08bb519260b9c5934097812e030c0e2800b0f9a1e4436d80d909ce2ed40af864126be08a450a89950d7d036604b832d0187030c04b80230282052c6b080d919be002c3e987d70d7a1d3c15693c125c6182430685eb0bd2109206cc00b0f9a48a406c81dd03ca010c0358b2681b306ac35282e101b203ccac293af1aed052e06180970046052c0dd86a5069e06acab88d2e837734bc2728cd08297030c04b80230282) (ReplayFast.packedGroup 6 0x63454b84b914f5007e011804101aa2a6c352801f00ea027454e800b0f96463c3e686db023a1a04167834711fe1c1477f82251bf256646dd40d59436007c03a809d153a002c3e69229023a190424881dd05b60744161834711fe072c75d818a8083007c04e8a9d001601043e6402f968a55b46de401f80461a9400f80d3005e286a069c00903c500be03a801f00461a94a8382cf069a027454e800b0f96463c3e692290922077412a82e10302053c974802f01a9007e00f8a1b013a2a74011807d0922077408e864103a1007e54b809d153a002c3e986bd0f9a1e4408e801f0187177c5bc8a9a815f07ac732409d804601d4767804d266e0c4c49381010dda0414bab817d219101d603a8a9d015e0274011807d14f502be004809d023a008c5008a1b146629ec16285db1c0229240bb8a9a813b082c54b4075801a04fc02684eb14362a2403a8a33124e03e426192e70e522a5c3bd93c280eb002408e8a1b0d4628cc53d892725ce0b142ed872123d21cb40838a48809f079cab5401f8922424454d401585c6082c52f852505c6082c55840098d1e4dcc04e869105be007c23a801500121a24027863d0c764e2413980cd0676069401a89a30356463200fc01f009e1a44344868f088201d204ec01f002a002421e84370185007eb7a801e80eb13440c1404f80ea3c94b7a801500ea3ca40048ed5013a1104027409d9e4a01d603a809d015e005400480c39e623b6c3028f1e815f034429a8e72813b110cb7a407580ea3a04792817d00eb01d4792863b0a0e01d400486890d1e18f4348854b019a3bcc44292fb01a606940c183e31d2d01d631e863b01c600540048f291daa013e3028f1a802b18f4348868f002a00ec0f08ea903964f1a00ac04f002a0024348868f00ea110c9b98271018501d603a809d01e60054057863b231a09cc069c63b26e6579418f409d802a002431e86910c761a3c74a92d90ae501d634882df0d1e0024348937304e2005431e863b00e9013ea038015001218f4348863b0d1e1f1491d826d04e246340808074802b0274066805b015e02740668885002a002431e86910c761a3c0d293730e1e0c7c13f89a3233a3a5a00ac0af013a0334004863d0d2218ec3478015009e06949b9870f063e268c23a8441087e3c92027d4070139005600a85e302a21f4c35e804f09d652f42d040158bc6146ca3380090d221a3c04e8885019a061c8c8826901a61c4464a801481a7034c04e80ed25f638aa076c2090139034e04e8885019a061c8c8849f0a3603b436880d281db178ca3340d380121a44347826909a23b5474a8ec10486253407c8ad6813b178c069851b01da519c04e973881db03b4348868f0f8a09b408b849081db03b404e81011c56034c28d85e30d221a24347818328ce11042a6952e81db110c076809d020103b6344868f0d22060a04ec6910139034e01186890a963a042a440af804602bc0698ee90bc61a2431d8ef30866110c21e8ee31dda1514770851b01da00cc37f93731c1903b677694671399034e05784411de502be31e863b061d014620e804c809f18ec1394015801204cc7048dff04863812004c0150012007e31d87790a123c9200ad6f50013002400a806d003e01a495992988013002402780af01a60eac02840d381a639e2057c04f001218ec34781371d265004219844125f64dcc23a9743015e03b41d590331dd903b631d831f2e7a5cfcb798eec815f18f4348863b0d1e00cc0b680e71eda09ba027c691009e02769b99034809f0024080863b013a4634347804e813b1a2431d80cf0dc205f49c48e2a80a3040434886890c761a3c0bd918d009f033c09b93730e1e05f423a849080133bcc02780090c760c7c1ce800b0fa61c2c04e811f002e47c2027c009053e1a44344868f2612013c779839d00163c043e9870b0d7a014408081832e7202740c88f2d0d2e182204ec63b06360a7c30d86230139014631d831b00161f4c3859309073a0a7c30d86230d2201444668189013b21c418840518c760c6c73e93090c7a068ca11813b0236479474b8e49021e05b2027c0b1015e186c31180508013186c3118009015e02c4984804f00a30eac1d0829d03420c2c028404f801218ec01986910d121a3c73e8ef3021e0c6c724818902362334080918d0305002631d80cf0c7a04c42b9804f016a0afc076809d019e1a2431d84092a5a124c00491c481db0eac779404f8c3e186c31d80b305160acc027831f01d904c60678c7d1d2d04be66785e71995043e34886890d1e049c926818280a318f434886890c761a3c080805081db186c31186910c760a34144828f06120cf42658f391e09030e31e863b0b69027631d85fb1e723cc204bc5e51bd5023e8958de280eb15cc70d40518d6605ea026c02301da109c0268a7301da025c04e810f00a24ef496d8075011e0b1c390872d020e28b479f80c30389041e32583672429030e0878051277a4b6c3938795293a29d2028c023012e03b4061863b1c02290c011809701da1a84061863b00be014464340ed8046030c04b814b01da295402f8c6e81db0274047814b01da01d4087809700461a84061863b01f213c40ab8a43103a207c0708a2d025e0ab45348a6d1dca04c408381e105721bda0abc4f10986043c07c814b01da025c01180c300be04bc17083810e4e0f643ca93f1038a)) (q (ReplayFast.packedGroup 6 0xd3c02185db2836004a023c0050086011c03a82f5004628fc03e970d13e901d6002804d008e008c004804309f219943e6922905ea176c03e8e0100ea01e618e8a2680eb5c3417d89f6808f057c63586610f9a48a417a8043147655cc504807d004500be00481ab0d4a0d342ef80d301365c9404391e52836011c29181fb27c5001632e85cb0cba0c6c002401f8cae19da007c00f2101004e011802f00261a8405b4013805e04fc0118013005e007c2e08501088a338a00fc02f004614040068013172e51e46818075003e30e47418c14803f00bc0118501001a004c6788075005e14040068013172e51e46818551023a192c00f81eb062a17b490787c1286221b4584878f0ea2137c1a89655020501d6009802f027e3402009c075005e03245ea8013071e008c03c8075178a130c07f804d033613d40098b73021a194c5eb83fd023a13a496e93ea81ff008c009807516e604741b0802f28f24ecc5eb401381fe01d408e85e701922f540838bd7005e16ec1568869003e18243dd874f26022e1434080230d424abc0098f08820f01d407f80c917aa0ab401786570bca18243da878d020e3d745e24107805e01340778bd281ff01d40af40c98046002403a82ad005e047406494f90f761d3c9808b85003e1a848498bb8819301d45ff811c818702bc156935680eb00bc01186a1075e01d40879479009a030c08385bb01fd030e06180c9023a0d8470792e6821f0ebc06481e5021d03fe06480ff18a1043e06180f900ea032408e82e10e4e1af42fb9339189d041e03a8c4c8193008c08380c9075e2d0a064c10701920ebc03a40c9805e1a8408e80c3021e140408d8c4d1b2a0b14064411b805e0e3c2809479023a0c543cf8441005e1a842a296a50a3606549a4920f189d043e06c801e820f00241c7802f003e15a403a80230d42041c957806b0bba0b247728384820f030c2b48075023a211457180f901c22cd207fc415005e007c61a85db2b0a0c0c60083a922d2313a061c11d01862504017801f13aa03fc2b481ed2a0a0f1412781d881ff2754061894100ea4c744b740c393aa007c4da811d00d6050c4e840b7833a016ca0392f880eb00bc03a8023016e030c1cd8b288187007c0178023016e195c07780d8816f008c03a8b43023a35bc00f8351005e1a840ef80d3195901d6011802f023a09041c78075057202dc2dd80c3055607941118707245203e417040c38556007c4e981e50bda4ce49418fdb074e1ecc1e2819501e61c641a588fa816f00bc32b80ef055607943e290a680eb0aac017811d0482195c1c789d1057202dc026850102b659cc0f085ed00ea0794852812d074d02de4e88241005e365427a81e103ca459a017c02f0186007c00587d30e1603fc05b806b008607740838d05055a088a083c11d01fe02dc061801f00d6010c0ee802f05ea002c3e5918f0fa61af43e6922905c61904afd959b104e574c08392d309ca09e40bf88a906e20eec0484107818600bc12d8b96816f00bc061811d016e34042728dbc816f02dc5dc80c3023a190405b80ff00161f3436d8791003e26540af40b78186070c01780c305ea002c3e7801f01fe0d4408e8641016e1394081cd011a0a31d42f382cf020502de061811d005e007c07f835100161f3497a922925a64b6c05b81dd01e6066467140ff820e0474061800b0f9a48a407f92d30236043cafd411b818600bc17a800b0fae1d3c3e68719003e34145a28cb12b4a460c1a582cf066d043e017813c820f03fc017813d01860474afd81e5168903fe01780c3172e057c56582ab2bf60472076c48b048d00be06180ed01f60474320801f005e03fc0af810703d64d7447f926d01e608c41ec877f1ae503fe00587cd0f224b3c0a180fe820f041c0af402f823a002c3e687910ad238fc967802f09cd041eb748cb081db03b408380c3023a05443e69229021e007c1a780230d4a06acab88b4528a6057a083c0ed01860474087801f069e008c35281ab020e55c42ed82511689043e061811d003e01ac02181dd02364c6c087411b818604740a887cb231e190400f815f2bf6209c2aa8022821f030c08e85dd003e008c083c009069e1a940d591a52ae24b52076c0c3023a007c1a78db30d4a06acab88dbc81c70a7c1a984a30a362ba206ec64d06ce3d2408392bf0d36037417440c39aea002400f80c31b7e01ac08e85db01c61a0403b91a51a0e37242f38b47266a12f45ed40e3968e372465982e717b5030e071811d003e03b40618cb3168e2f6c16396151b91030e3d9801f0186021c12740c3821e030c345811d2e0e3722087c11d0946574c6e4410986960684a5f40ed82863722071c0af17b50356084832e8187002400f90932b0a36fa00fc01f124d01061ee804c803f29ec0618041003e008c0268a9712c252b427e84471532507c54d40c39436007c08e956d1402002c3e986bd0f9a030c53d40758b82056c8f38b42803f01d454e8a0100820474026802328f22a64324801f14b6286c2f682ab057603a454b8a33013b170432b967280eb01040268023153a51e4280811d003e296c54c86490bda01d4524835b22f621bc0ca84a32d4901d654e80230d42034c53d40418082105450d8a9d2a9e13fc33187cd0eee03e4a73931103ba29ec30b84d707b20f742d98a968083010401186a1082a467a020c4eb1436) (q (ReplayFast.packedGroup 6 0x94a004c04700ba010c00a80050cba00442e4801d001201b403492b9259a4aa414d8858803b010c00280350bb6197400885c9003a017475d81190c5a04f40d840098cba001400a80430022002c3e986bd00f200d42e487cd2452176c00e805d1c9a077417080f3001206c203ccad702be0aa405e405d802a0014021803500ba1f34005405da4521c645068abb0552392c55b94ad236a289c03c866528a6550451f883914a6089447f8a66808700d400a800500d601f40218a67156e279c55d4043806a001403e805c806b00140488011000a024402181dd002a00d204fcb651c962d82048c0050086077400a8c3f256e2f0a01ac00b0f9a1b6c9148d8f1786362c9698e4b2b723284156822511fe33ba00ac09f006a005404889fc806b00142ee8035069a038e0a78012806b001404f82f5002200d415684e507222aca04fc005013e010c071835126e6221481a40e3813e001402181dd02a21f2c8c7864101c6039c27295fb104e155458240e7800a010c0ee815f26362bf40c48b4481c710d40a8409f800a01ac00ac01500250246b868a82802b001433f81510f96463c3e692290bb6005417a925d027a0d1c0488641104e5c3498c89f6812328240af9453149d005600a814900090056002865d031e00142ed867f0cba00740d8925d027a5ccc00a403594c6027c5304015800a197400885090b9217ec8c0908d20490016002803501ce2ac4556970d1409001601a80e7156200d400280e71559001604883490d020c8401181510f96463c3e986bd0c8200d432e959b2bf6574c2f3882709ca0abc151847d02fe0014071837105c600543528ee681c759bc3a1400582a21f2c8c7959b0c82209c0bf87d30d7a574c23e80e7082a00141718371266208bc45580c9119d024601a802301220d3407140918122039c64c849103ba05443e6922901ce4b4c50f40918bbe02440a780e389ca039c52f409181ce2a5a01ac1b90cba00d4048801305ea066400587cb231e1f4c35e80e70c82062c0718d148333002c3eb874f0f9a4bd491480e71a322fb4971806706a63ac4661409181ce361c04880130317190417a800b0fae1d3c15686bb26020d4c758818a8123190417a800b0f96463c3e986bd05c6039c68a88ab173657ecae988272b360a8c0bf80910776117c4cc418b81ce32fc2728c788313051407d40e3904e574cafd80e32b3503ee1a58da11999039e572801300161f343c8818b0332039c0d0856b099a135401180fb0ada0774248835107b60f7c3e5918f0fa61af436d922904824b2c0d186410d620b0c0df81a5193a222c0c48c70834b03ec1a8800b0fae1d3c3e686db0316051475891eb06a60dfc112823327ca307428d84471f1a3b0c01f94cd19d5068e1a882411942363c46d8bc3059e051475882dd23d60dfc1658233050230720d0c18b00161f5c3a787cd245218542a98c9d19d62a0c6b98e6b01e614aa073c18b01ce062c00587cd0f2206640ee92cf193a004cb5e8a828333062c0cc81a10346002c3e686410f96463c36d938b104e0c8c6fc41a380161f5c3a787fb19d506860c58d8f0316002c3e6879124524d7c26a92db178506660c5800b0f9a48a43c880e703ba4b4c27341978bbe11c41fa846c83175b6c0c54191a5424f620c6c36506d62dfa0c5c00b0f9a1e440af935f07b2139c0ee86db01f6154c58887d30d7a177c5bc8a2681f70dec07d800b0f96463c3e686db0f220b8c1c7818b2492154c967925b0c82179caf38df9104e0c6428d817f038e111c35884c10a26004a0c5c4390015062632095fb2bce574c4138df9056205fc23e8d9c830f0b8c5fe932083074dcc75b96952bc90606280800c80cb13b4026402f80262abc6f6802f00ca345a017cdd31bd237b42f3838f005e4bbc62f83530c9a209c3f386bd267a45d2017cd17005e345c5ac8beb1bd20e1c1738cc0805f00bc6c2415da75e004a032c15d055a2abc6d38de90c96367c2f3806518bd05761c78cc902ba0e3c66492e282bb37a43a3918f104e192c6d340c98bbe032202fc5010d42017c02089bf1b0e03e45438d7706620574599405f937e13ac0c080f90c2e0e040c082c703ca017a0c0c4eb178603e46b582dd0986305c394405f8a020134275818d1b0e2ccc5438ca10bba017a08dc7db184e046a0bbc8852d49058e0cd850106ba4d920adc02302ee33d45ca8ce103d602bc383815b244e088a0adc1630d42034c0ad417b8c0a52620bbcce1172a29642ed8cf902c601ac1c68b0705ce31ca0b1ca59172a33ec0bd87cd245233840b18cf500d62c1c009820f28a631ca0b1ccfb29fe058c0bb804c82f7058c0268cfb080a4c4a0b1ca5919f6058c67a8b9519fa53fcab68151160e1f343c886db19c2265467c4067a5a64b6c0ee806682c733f40b18b0719c201ac52c416399f633840b18cf5295a5814075416382c64bc20adc1eb19fa31ccb7492d319f61c9c3ca922102b6008a0bbd6d319f105d6758801282c702bc5ca415b87ba53dc026947901d50026004816282af0024132414f8012506a0a5c00926fd04f600491a48277002484941378012167a099c0090a6d04c60048e00823b002446e411b8012224a087c0092e49041e0049292820700249c140ff80123b92064c0090ef902de00485428137002434a407581f22842023c7c5000a011c011800905ea) (ReplayFast.packedGroup 6 0x244a838d9701c60d4c05a80130362146c260863725360d0c112946b011e0b1402e40b581c60d4c098809104761e24a83802f048e111c03794f126e2551425a8249032e125c05a80350c5218cc0d6939f0b71038e048802f0262091c1a5833f0c6e06c402180b5088e146ca9d8248812304c41a586a701fe02441a0833f04c618dc0b281b103e6010a048c131048e0d2c34083530196098c19a81650122061407193d50025038e01784472a8a092432c814b1c22115a065c353005e04c41a591eb0c6e18ac31a82cf0362010c22394f100e61f84aa282970b720922064c143005d02d611d834b2a0e06c402194f126e2578c24b80270ac654dc2504079810e042409891e504761e241c180b50332004a039c34b23d60d040c982c0807300e4010802f06961a0409880c925fe146c3538145029214f401f816500f602d4118954700f247ac1a081ad0c6e18acb66828d052e06c422380cb0492089c18b953b047a444201cc34b0d02060c09880c92a0e4bfcb898039092e06c431b811901d20cfc03981ad074a0e8c04081ae807303240c1813104761e24b89834b016a00e425a861d021218dc31a82d705aa0d0401f825d036242642ca40c982620d2c0098035008601bc31983d50bba06b4039875f0b09004e0988012816f04cc340808706a2177c098816723ca14f405b804324e24f4a063c787137101260c09407037a4bac0de80c72e8a08acb9c80e30b9e13bc326834703fa1a942f396010f661ed43d887910f1a463cb6f8975104e4d9449683530b76012492e865507723a2c91240c7837a08ac07185cf09de0d1cb9c800d0d4a0324496908d040e3c841a983b9076e50ac33980c6819307f406481bd0456038c2e784ef0d4a05ac9b2973925d6179c2a9811b0f1e1e448c787b32bbe14fc303411ba86208a42b5407580ea0f12071d72f037a08ac0fe86a501c60c4c32b83b30976046cba2923b0f8a03da071c1bd0456003491d80590f8a016c00c80a524960ecc071867309e65d120fec1bd0d4a1a0434381810456501cb97805b077a0ee405280a3242506060c0822b037b03cc0de41f5a09a049c84340e58a12039433b408b808e022a0f1c4150951071e20a83fe809b108402641c5882e01320e1c41b0099070627d804c837f106402641bb87fa0132009c517002506c628c80128333113c009419788a6004a0abc451002505262938012828b14a40094131828a004a08cc4c5002503a6263801281cf19fc0094039868e00e2071c0a708a901e61a5807881bb09dc2d64091869247da047c037005e0544047800502860812047c20500d600da045c151005e076404781df0116001410285db006e008c1a780e2811f05041ad861105210186b148337104d00de017802301ba001411780370aba0184121867f01ce0244064946902920ab46cf8713011e0d4c1ad865902ae0462048c02301ba001411780610bb6078cb008091049612f4098814881bb00bc06e81e703c608bc01182430cfe03240a485df005e039c2f380e929f212c460d87b281d3039c017804d01d2111c1ee91ce81d308bc01182430bbe00bc073819701fe03a426285130a7248ec23840e9809a15a40744197809a15a479980e9832e128c1ee8f1681bb090c33f80e7045e008c2f392cf2c7a1e443d99601029203240f140378046176c01b85c9044e17ec080822b2051025e32b8e810ce9020e5ce8d1318f63d5468d407d858e0b140c4407985ae16da033d22925ea019a017c07900fa071c01781b1037607140418199054e0b3404b807d038e0d841c987490e961d1c97a8731231e03740194083812e06ec0e2864d00fa071c01781b1002605141008071049e0014155808301d24edc12485e30a3652b47878517289618a40e041bb805e06c4009807d038e025c10081fd03320d6c03e81f5038d00be017815f012e01f40e3819906b61b1c100402f805e071403e801302be071c04b81bf0376038407991af040100be0e18013028a0d441678eb123d60dfc1198023183a080422791e5240a4d6a002c005005d04be002812e849700141264061800a0182019c005006509260028618848f00146f04243800a2a7211ec005229908be0028a84845700148c64227800a3ce210ec0050995083e00293fa841b001463f420b800a30f2104c005166108160028bc0840700146b44201800a36320f7c00519d9078e0028a0a83bf00145d041d9800a2e320e8c00516f5071e0028d20838b001463441c3800a24420dfc005121906ee0028dae836f001460f41b5800a2c4a0d8c00516c506ae0028b66834b001469241a3800a36420d0c005199d06660028cca831f001464f418b800a2bfa0c4c00518150576002889c82a300145fc414f800a2baa0a4c00514c904660028a5081cf001455e40bd800a2cf204fc00515a9025e0028df481230014512408f800a28f203ec00503722ae203cc005157101c6002824f2b0a00ba036d63b016901760028c690bce31b2023c00517fe2fe2021c515002500d64e08012803b025c047401581e60572008c2ad1841002e15482ad161d00261568ada800b008c02e8043006a00142ed865d00120bd435281311659002600280350bb600241f486b700e2587c02e84b309621fa4a568043002a002c3e687d30e321af403c8011053e088472c9437092e0af2008c09f03ca)))) (q (q (ReplayFast.packedGroup 6 0x82e006921a84130034984420588060012101d20700090806784800483fb30e400241f985a200120fbc00d279d07d600693d883e700348b141ef801a27720efc00d17f90766006948c83af1d6c00241d18dee00120e4ce13000906f60068a28837300343c541b7801a301a0dac00d2b5d06ce00683328363003485c41af801a5a320d6d6a5000906aeb39800483530034a0641a7801a276a0d2cca30009068ea3c80048343532c002419997ea00120cbc67d0009064e4288004831f003442f418b8a0200120c4d1c70009061633a8004830719c400241818d4200120bcc66b000905de32b800482e31954002416f801a33ba0b5c00d14c105a60068c8082cb0034638415d801a299a0adc00d182105560068cea82a7003452b4151801a2e4a0a7c00d19d1052e0068ce68293003452f4145801a27e20a1c00d071105060068990827f00344cc413d801a247a09cc00d133904de0068b9c826b00345cd4133801a2e8a097c00d133504b60068d12825716ec00241298b7e0012091c00d15b504760068b6a8237003415c41198b820012084c6730009041e33d800481ff19e400240ed801a2b0a074c00d1619038e0068b1481ab003449c40cb801a2c12064c00d184102fe0068d18817b003468f40b7801a2dfa05ac00d15dd02c60068c7a815b001432b815281570ddc002403d800a3a44052803d04d6085c2dd972c81533a4405386de8143003418a409f82625972048c00d02b50136156860d0f6a1d8c0e080410099023e0068a12811b001435091be811700345b487d48057066c92c84ee803f007c0158022810316bc0b4803d21d25cb4349916a803f008c002801f01021404309805900b6402c00b80a3023e07d200fc0051dd6022ca03801f0a02020200fc00d000a501c97d937303665204b4996a72242061400f85bf0271022e97d8735280e402c82681292286110c8a24081800a450c61c808120161ccc826812b25f6421a040c12d0252421c39a904c8057003400286a10336020433c867d18721954045910b0056170428f81eb02ee42ba045c00d26125a34a1581230d82451c17289790bda25ca040c0050a0200acb97910a80570aa491d940700b2016c7d19087002e00ac0518e99023e05bc826407d83c2429a03dc0272b5608cc1804079800a00341a495ab2a860e2a03bc00d0442075a039c00d000a0ae48838673222d01c606983c480df17740b8406d83ca179c1d3401bac623a0402d8059200e402c053801b038a1034804406b80824882030c6490c9603aa006c005027e0032024c22917790036b188005001a018433981f702021414024901f000a003403081f7020214140248067800a19cc9ff8e81204207148114061800a07dc080800d0a0a0124b18900727fe3a0480481c52015011e2f39738808b430c86381c5218900e689b9147038a44fa01bc0011e9e44ec26d81f8806b13740754033800a50b43c887b30f321d3c3508460805f00140068aa115522a8c0bc8482800b00dc0dc80048043130c32586b0800b00dc00281a3005e011401a8021000a08140c7820906a200e4019957880730d6c0ca8b2f0fc600e44134035806a011600281ee806b001402382ab006a01140d3818e808b0d2c167802f0406179c325959102623c4201ac0050409004e020856a800b00d40178013011e01ac16380052c26077406a81430349004e0178035002601140d581b5026a02f2022c02f05ce022a01ac013041a076401a818b025e011201ac013034201ac0648004802700d40094047808e004c01a81a3002600d4017802100c24c741054061802600d40f74047808e01f4036821d00ce01bc030947b029d018603e821d00de01840d5820f23090186156806080df06940da8291005d019e10e806d008e01bc0db81a503de193403387e3104e00ba037c21d00da011c03786c7041501be037803381f200ca037c15525b501b6023820d0312057403e821d0342063ca3d818b00c20a7c15282b11c8e077416d87252c5e1f745e7922902de02fc07640619b3e00ba023c04703b2004c01a8204808f077c0e8808f02a2011c04f864d028101760d4974880873c0c0e4936e807f1ecc3d886db231e018201cc64b040500d6345803500e1008601a820900261a2c038401382621a0401c806f014202a405580ad0042004c09e852e807300d41a580390c6618d43138106807300e402e86810696026c01f8013036214f431b8165067e47ac062840a807f00e402e8681027a0d2c04d803500da010c3cb853d02ca00fc03b91eb00e656ac0528157011901de1a59447240a055c91995b280db00e402e8035069618dc08c91eb0f5a554422b82350c9e481476e800502ca0a0c2c2405d8d0204f41a580350162052402180130c6e111c0cc849509320cfc8f5884d005e5544a238353023a05941248227032a55140d58703034900e603b8035826200e4002808f006a004c02184470c6e0d0c01782250aa63b0c3d38751286100d602e818300420d2c01a816500da06a403c406d86960d0419f82310c6e3b740a48042806b01740c180210696020403d8035029202440a2806c812301740c18021010200d403d8078806b00d40218119035901e602e818300f2052420580cb034501e605b805d869604c402e85df010e04dc35390eb07d601e202ec039000a00bc2a98131048e) (q (ReplayFast.packedGroup 6 0x494c7409407043e028c014801f023e166c01c802b001e006c0e2825c805700040c5940724a6003410086e1247603cc120802b2e9201049b24017804600040c5801700b1001e0118001031600bc30980010316003410085c50b121f147f2923b020a494c74080072012401c1fb801e805f008c000818b030207e4013402d82764fa40f680f90a8d00ae00682e32092401c7d086dd210500a600681770b4e0b3c05181a92b7d009e006817700b6016405280a30032005c109811f0b4e050c183400d8242003200dd04b210a049c804400f83c205b4112909c801b008c000818103160034080800f03f2006c7ea804b004e066c48d87c51fca07ac09f89c501c22792013c001001a0404007801b1faa062c0c081f9004e00a40159007008228da015d253000100a6086809106c22a4a013c01b0002003c0c5818101ca00340809005034e1b8200dc001001e062c0c081f9001a5ce42779365003600ac020925303ad006e1e481d8801f0004006800f09de24b40c581cd2476086406d8e1f01ee099cba2400f80020034080818b00350036000818b1d02501c91d972f00b6494c3e2805927c2184c2d780a5034e017400c834b046e03dc0c3800f127900060068001004611040cb400d8046080c0cb400180ee008c0068001000703441934001801a000c08d824700024434b1282330016096412a4001803e003401381c300a200048998e39049500060cb800d048e0254935803d0001009e85881c300a242b492090aa801b091c011819702320034012c1810a361512006c00303c2046c006802501ea42747228b3b03610096001811b001a483c005909d03ce398a001c24700ae01dc02180030412082c0d780cf043a4e949b98025004e00a4180862b05aa03fc083820f02324a12013c0570866009a014c001001a00a40f781b7249e00dc08c851b241e06e2014d0472cc244a401a912c804b4dcc00180cf041608249d2821d00ee06bc14f80430002090400687d923aa1cd40928161004a051c0de841321f242048989661200a3e7c0b9816b017200b46cf822c8007015c021802f03ea009c220843d0046060407f86250c56189c0018199034a177c0d0808508ea1cd497d846d04c221f40ed95bd02ae00a2001c0230302015c0138441003e10f42198119005e09049b9852d04ce15349308545019a464401d80030e6a01a2001c01f00ae010c000800d00a61b4c08881e300061db2029c043000201dc0068231036e022c0dc81eb10d500ee0f9840a8007000c1b2836f02b500be01381df007600bc0294069a25a44a47cf91270422411a017c05701fe18a401d811903f6072c0e78af3032211040ee8077014a0314066807912921534017405780ee008c0c0819701fe171431385dd02b1010e02182472d42015c0348171040a03fc0a6936e80d3010c12380572d4201a400682150f06508412c96832d2e00649b7807b031202bc053914b216202a489640af801a44fc856912901532ffc0f581b9023248ea053c00d014e2ffc05490a903d6096c91d40a98bda06da053d131042e414a02bc20904162fda021c2472d42123c0b8820501fe1a2c34681d50085003602b800d0326029c083819702ee50ac0008ddb040e3172053c02300ae0464053800d032607f4a1580010152081c5be8c6103d6134475540a780ae452408c8193004607f405380a99bce319c6f8962717e5029e00680570326008c0fe942b035e082c84d8f4e80af015c777800d004606040cb81fd01fe05c4a15820b023606bc2e28411255e3d3c55b4057801a01dc0118181032e03fc31380a7003e035c113811b0b8a51a402b40a780ee003402881c3019e5cc402b8f8b22650036006807782e2077c07f400d801a02f40138077055a4434053910923a248ec07880a908de362a053c1c3037e007c91f910680ef009c0068bf3017a04646f382ad015e030c3a484a30732376c032c195035900360068027832e008a006c027023200340008207014d009e032800d801a0a5c14c80b3048e08540138251222201dc2e2840d049e442203bd105221a08540e98027252e046403b830108265a5c08a81ee84a3003414b80b3048e085401381d300320a6494b82210602104cb4b8e1d003e181489f913120a6452c10bc4dd03dd00360068247042d0036000820704a2041c0bb800d221d0946000820700ca0464053c24716fa31841d780c880cb000410380a72c4a008c0fe80651891029e10385c50ed20c9c2bd801f014e180c128858b004610440fe800d221101de0f0827f00ed09763029106832704a40c9425b82320072127c1190376093a12cc215042e009c18642578302152212ac1bb227109468a58051226d050e1678142849f17946d8424d8046092e0c08544849303448eb424783fa008a068c0cd01a2090a0efc1810045061e0c381df187d090e0d68022802301040a5400d801a004211ec00d2b39025e0068354800b025c0024083801a020a04ec09d000908ee006911a82c7058c0024009801a00220c8c00d0321002e006800a831b00340c64187801a061a11ac00d2461017e02f800481df03bc002421f843e0012119c00d244d07fe0ff8004845f0e6c002422b87f60012110c00d044108a61ae8004844f00341e54225801a494210ec00d0d81083e00692c68063003401840f5801a03d2106c00d0c5d) (ReplayFast.packedGroup 6 0xf401c802729f21ecc3d887bb00461e448c7874f278206540d682570946146c25f80470c1e08ac009402797fe002e0148001004e04a4002800b10ee2fcc9eb87990f221d3c3d994f90be218342f792e327820304122874503c500a601383d91786008c3b38a26804f03645134021a65a50940274005804202ac09b800501da008401281350f8204ca012c1190001008600280ed004204d41548001025604dc01c813311c21ec48c793b90a3605f412640218082001407681f70ae21e6438693de800b04cc00280210002046409581370bda057c2ab86090f6a1e3402893ec804304d4002813302be0084020935f0f221ecca19402182be04d40998005000200f409485e7004204dc30486490f66526c36d946506320d4c0a8844700aa177c04d4005803204cc0028137006a000401c812902be04d40208f170946090a002c005026900660008039007a04648cf8022800b0aa407680010b1215a42e28133000a19242f680b7293649e40c680210032057a010c351011d00662f68649293651949078551055a063c15480ed055e0a8c14f801908fa08fc3b080250f3a16340bd88af22fe3b1c3c78323078600840e340258bda594c2ef81508033181c0a887b30bbe594a002c00b055a04dc2f68649031e0aa407682a306420d24025811d059e00640028551241e526ca32817f06e2057c1dd803f017500661a48001023201ba005c2ad0265000e0008003280e1104110803500020464154800b01ea08ec0008039004a483a001c221000600043098129001617b4324811901ea4a2c052803b2d2a38d400d82d301be084c18883530131000e11080010072000c09481190882002c07a920f2a5208f2001c001007248ec0018059044a016c00c81c1014a0ab40138fef055200da013c0390436009c11c8f7a804f00e401b81b11ff204ac109401f8072005c17084d109aa42943559116802f008c01c872724521af43a4860d0732128c0324005855a04d2000c001000a005c011801f004e012c4bc809d00fd009e0c0894d0556009c4bc89ef2e420f144999585137d009e4a68181033605dc0c2800700be07942ed8103008a0f1200fc01b0002001400b8023003e0274112811b0052009c48b40298336001c0f29283214e0f1409880fa802f005c00fc0050bba006c0bb80230356485a00bc0230302000409e800502825614017819a800b008c00b80050002066c0c0802d003e279409d8029078a253415581ed008b042c4f7402d830204fc09d83c5058e00a406a8f3d025e068c020802c8053060412083510bbe08a414981aa803f060400b80050002066c00f81f100e1007e000819b000a005c0c0801f02760efc1e2401f80022514155811b02da01f200bc00102820ab40118001006206ac1f880c72e5e4462002c0050002066c3f6813d126624ac0118925003e246c1b080e12aca058c00b8228803f066c0bb81ab000e08a2002c9230003000407c8023003605dc0d581810092000407987c5000a58c49ff8045003e019c50b80d30051007eb18940726e6036400f85af158e485c2a040498096008c0308049157e2df408e962d05562ffcac840498002019c0bb81ab0091019e00397448093000407993730f8a501cb18801f27c2016c08b81610b0e06cc024915280c3019c0308b7102ee01a450c406780022df4b9c817700d101860af864b104e00043f386bd00c2547c0a840618fd61d3c0c0807725c6025a029cbe7276604d2006c1a10045000601880610062003401181810002061200bc4b101190036006806d0045003600b800d03c2019cb1881350362014a00bc01b001a05dc08d80ad004601e40768613002d01e6056806680db00c40d5400d8046060400d8177030a06ac0068001ac6203640808001203d0036011801b02ee06ac03c809109e2130c00681b105c20e0439380410e1603d4111400d801a01e4011822f019601b40aa40798046006c0bb81ab00cf184c033407781ce043a034c1ab01b1019e156972f200501860d58022801b00340118181006206ac0c282ad00be08bc1e3827f0419003602580c902ee008c0c081ab030a018430a82c702d2019c071805f1cee0034ac280be80cf0604069805e80c306041e080e300c205a4069816e80c301ac05f80e70392057202ed37302fa5d5c2198f732146427c37f90a080af0d2406e40538082430a028c1bb0121012e171801a808f018434c400180ce0002021c1ff000100c60188000807b060c000403b82f2000201cc109000100d601a8129280d00de07680f901a900d601181710356501a017c3c5044a035408981388057024c0cd4029ae7201d41ad8096804f501c90b801fa6e61a4c81a401b81420002007c1e50245001e000810100620904003800d0046046c155800f002f0904077923b00b2016c3e285c70032029411c400f83c217f47f1400d827a008c0008101000e023c12080a103ca0b843938795001a068c04e811b03c23f8c005942d01e900360e0809109860e040a98041045e0522003c097000e4bac1538241004600349b283e32c225b7a006c00125d600c4095811b008e03bc7389124800f00044968007054e00c4b9c908d11c23f6c01187b1032a0604077918f2772467c7409246800f0a9c120936507c65844a164001801a008c10080010316001c0798017020a500471986e1004e))) (q (ReplayFast.packedGroup 5 0x4002004c0030442046c000800b0b1200140f2801903c227940098026800717b42c48003001e0004012803900120ab417e835306b600340ba83c4801b070401440098006003400f82a70011007e0ef800f0006001400685ed05fa007c0f28ad92b0a2b7a00fc0030002046c00f8004801f000c002800d0bda1924005800f1c8a2b9ca5782a7180a0bf41a9802105b60b0c04f40218bda0be2007c00300161624002800f06a60d6c01380f50042000400580f5023600140b6801e8043000408d81e1000a004c0f2817515f5004e02e81d0801f17b432482fd0d360a9c3f187e5128a48a43c680f905ba0b8430a9498800717b4324800b000a003c1a98003036204fc07c94fc8007003c1a985ed000a000c07c82250f6e5192007c00d0bda0014009800102360084091800f05520e9c26a84d100e615ec0e84021802617b4002800301f200dc11281e50c121ecc0ba92290055000e0008039004a1624002802103ca000c06a4021800a00841d380d48043000401c80250b12000e0e080030051004e2f6800b000a03a40d8813f01f20e9a006c5ed0016001416282072cae003407e80e8801b001407e81df000a3c842f682c5040e595c17181b52b0a032a005c005001603e4006949103be07a41e2813b137d00360ef8005001603e42f6800d002604eca7b87910f6653e40a04013802617b43248005001603e40f583c5005652bc393953901a9004e0ef800d001603cc1a88013021e021c47a847902cd004e2f68649000a002c07c81eb00260f14a578140802700342f6801b000a07ac167894706a6027a006c5ed0c92001400580f903d604f403394af00ea248c34083490bbe0032005d179000b002c0098005004a02ac5f34005800a004c000802d02560ab401c802117e62ffc014402d833a008c005801317ce00d4000803d00721532014d72f0d52448a009c589004200141568001007200a40098119005a57a4000811900720a2c1248212802700a40008039000a0ab4011858900162fb4029945700260d6c5bb8acf01122e22016c029000200e400282ad0b1200842e295e90052000401c8005055a008c2c48021023606bc79590ef0392081c0af86090f661ec436d918f144e283c58d8373142100a62f2815e804f171400040218002002c010819b09e22f22010c11900864802009c2a70c9217b44708fdb0f62065412b918f2331002e00280010072002c009802102522b5c5f980330045008602080050026002c0108ad6802700140098023004e314c0af40278ad200042e2800b15a22b1c907851b0331004e0118001007200f41158035000a066c0d684a30099002e002800b0002) (q (ReplayFast.packedGroup 4 0x748134009800e00640048005000613ac005801109e203aa008c019075e277a007c0190011003615681e5002e0b82005c1df045500260ef80010012002c001800d008204a4007813b0105003e0008009001a0104094800302d500360ef80050012000400580032442003409480b1027605aa006c0050012002c0f585710f321cac0138035001a07ac17080f311ea0762006c1df004e00d4004800503d615c43cc872b0e3e4884005811b03c20b8407c800d016a04ec0a2400d8552094c0cf9078801700240058041000a00340f5806b006a05940a985710f321cac00a82e0801b009c005c001000604a40a74009827e000c096800501f2000409481c10012184c007400983be000c0968129007200d4309923b033a02042a68aa08007077c00480110016000c00680e7021e052a008c003001a009406c400f80220fc480f803920390036006800b00120522006c001007200940048589027a025c080815d038217b435490268013006400d8031000a000c0058009156216249d9835306b6015c52640098b120d4400080270f0a361c9d9806306a605d464c40078002010c01140038006001c0048025000608d4000803902360404033891703824002004c00300162812001c00300160014000811b044200e40048b5b129a009407c81c10c26) (ReplayFast.packedGroup 1 0x3c00380ab00060024003801900020014008802303160ebc07c800d15562d541a882df0bf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37402 : (runProg 6 (evenMask 217) (s37402,get4 s37402 0) p37402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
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
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s37402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4003 u76 76),Z7124,(R u1 Z3 1)⟩,⟨Z917,(R (R Z4929 u14 14) u45 45),Z917,Z917⟩,⟨Z1788,(R Z5423 u45 45),Z1788,Z1788⟩,⟨(R (R Z2876 u120 120) u127 127),Z6048,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,Z4321,(R Z7444 u28 28),Z290⟩,⟨(R u7 Z1145 7),(R (R Z5007 u14 14) u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R Z5520 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6348,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4679 u117 117),Z7674,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1381,(R Z5234 u127 127),Z1381,Z1381⟩,⟨Z2285,(R Z5626 u45 45),Z2285,Z2285⟩,⟨Z3503,(R Z6594 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4817 u76 76) u107 107),(R Z7851 u52 52),(R u71 Z733 71)⟩,⟨Z1591,(R Z5328 u90 90),Z1591,Z1591⟩,⟨Z2608,(R (R (R Z5737 u38 38) u48 48) u127 127),Z2608,Z2608⟩,⟨Z3718,Z6962,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4079 u14 14) u38 38),(R Z7156 u52 52),(R u65 Z30 65)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R Z4947 u14 14) u90 90),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5442 u127 127),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u121 Z2952 121),Z6126,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4419 u127 127),Z7515,(R u71 Z318 71)⟩,⟨Z1184,(R (R Z5036 u14 14) u48 48),Z1184,Z1184⟩,⟨Z2024,(R (R Z5541 u38 38) u127 127),Z2024,Z2024⟩,⟨(R u126 Z3302 126),(R Z6412 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4739 u14 14) u76 76),(R Z7728 u52 52),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1447,Z5253,Z1447,Z1447⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5648 u117 117),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3563,(R Z6684 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z787,(R (R Z4837 u76 76) u127 127),Z787,Z787⟩,⟨Z1640,(R Z5350 u90 90),Z1640,Z1640⟩,⟨Z2651,(R (R Z5800 u48 48) u107 107),Z2651,Z2651⟩,⟨Z3789,(R Z6993 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R Z7238 u28 28),(R u65 Z67 65)⟩,⟨Z1076,(R Z4966 u14 14),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R (R Z5473 u45 45) u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z3019 57),Z6208,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4508,(R Z7537 u52 52),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5194 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨Z3341,Z6478,Z3341,Z3341⟩⟩,⟨⟨Z631,(R (R Z4776 u45 45) u76 76),(R (R Z7757 u28 28) u52 52),Z631⟩,⟨Z1497,(R (R Z5285 u45 45) u48 48),Z1497,Z1497⟩,⟨Z2499,(R (R Z5679 u107 107) u127 127),Z2499,Z2499⟩,⟨Z3611,Z6890,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4868 u45 45) u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R Z5371 u38 38) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2706,(R (R Z5827 u45 45) u127 127),Z2706,Z2706⟩,⟨Z3837,Z7023,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4263 u90 90),(R Z7276 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z4986 u14 14),Z1110,Z1110⟩,⟨Z1953,(R Z5498 u127 127),Z1953,Z1953⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6276,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4603 u107 107),Z7598,(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5213 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R (R Z5599 u38 38) u107 107),Z2207,Z2207⟩,⟨Z3427,(R Z6538 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7794 u52 52),(R Z700 u110 110)⟩,⟨Z1560,(R Z5306 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z6915 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z4890 u76 76) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1735 u38 38),(R (R (R Z5399 u48 48) u90 90) u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z5852 u48 48) u127 127),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3881,Z7083,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4033 u76 76) u117 117),(R Z7130 u28 28),(R u1 Z13 1)⟩,⟨Z943,(R (R Z4933 u14 14) u117 117),Z943,Z943⟩,⟨Z1797,(R Z5427 u117 117),Z1797,Z1797⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6058,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z294,Z4371,(R (R Z7451 u28 28) u52 52),Z294⟩,⟨(R u71 Z1158 71),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),(R Z5525 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3200 126),Z6358,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,Z4703,(R Z7690 u28 28),Z493⟩,⟨Z1389,(R Z5239 u45 45),Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5631 u45 45) u127 127),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3510,Z6628,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4822 u76 76) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),(R Z5334 u90 90),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2613,(R Z5745 u38 38),Z2613,Z2613⟩,⟨Z3754,Z6974,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4107 u14 14) u117 117),(R Z7172 u52 52),(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R Z4952 u14 14),Z1038,Z1038⟩,⟨(R u68 Z1848 68),(R Z5447 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2956 121),Z6150,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4437 u45 45),(R Z7522 u28 28),(R u71 Z324 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R (R Z5041 u14 14) u48 48) u127 127),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5558 u107 107) u127 127),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3317,Z6432,Z3317,Z3317⟩⟩,⟨⟨Z550,(R (R (R Z4744 u14 14) u48 48) u76 76),(R Z7734 u28 28),Z550⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5260 u38 38) u45 45),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2431,(R (R Z5656 u38 38) u48 48),Z2431,Z2431⟩,⟨Z3569,Z6698,Z3569,Z3569⟩⟩,⟨⟨Z799,(R (R Z4842 u48 48) u76 76),Z799,Z799⟩,⟨Z1646,(R (R Z5355 u45 45) u90 90),Z1646,Z1646⟩,⟨Z2657,(R (R Z5807 u107 107) u117 117),Z2657,Z2657⟩,⟨Z3806,(R Z7000 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4224 u45 45),(R Z7249 u28 28),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z4971 u14 14) u45 45),Z1088,Z1088⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5480 u107 107) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3029 57),(R Z6226 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4523 u38 38) u45 45),(R Z7562 u52 52),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R (R Z5199 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5580 u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3376,(R Z6496 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z638,(R (R Z4780 u76 76) u117 117),(R (R Z7764 u28 28) u52 52),Z638⟩,⟨(R u126 Z1535 126),(R (R Z5291 u45 45) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2503 u110 110),(R Z5685 u45 45),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3615,Z6894,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5833 u45 45) u117 117),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3854,(R Z7029 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u45 45) u90 90),Z7294,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R Z4991 u14 14) u38 38),Z1124,Z1124⟩,⟨Z1963,(R Z5504 u117 117),Z1963,Z1963⟩,⟨Z3104,Z6292,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z427 65),(R Z4627 u45 45),Z7608,(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R Z5218 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,(R Z5603 u38 38),Z2213,Z2213⟩,⟨Z3441,(R Z6550 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z704 u110 110),(R Z4800 u76 76),Z7822,(R Z704 u110 110)⟩,⟨Z1568,(R Z5313 u90 90),Z1568,Z1568⟩,⟨Z2560,(R (R Z5723 u38 38) u107 107),Z2560,Z2560⟩,⟨Z3668,Z6920,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z878 20),(R Z4896 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1750,(R (R Z5404 u90 90) u117 117),Z1750,Z1750⟩,⟨(R u56 Z2828 56),(R Z5858 u117 117),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3885,Z7087,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4055 u14 14),(R Z7136 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4938 u14 14) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5432 u38 38),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u57 Z2941 57),Z6068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,(R Z4393 u48 48),(R Z7484 u52 52),Z298⟩,⟨(R u71 Z1167 71),(R (R Z5027 u14 14) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5530,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3206 126),Z6380,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z514,(R Z4716 u117 117),(R Z7696 u28 28),Z514⟩,⟨Z1393,(R Z5243 u117 117),Z1393,Z1393⟩,⟨Z2339,(R (R Z5637 u48 48) u127 127),Z2339,Z2339⟩,⟨Z3521,(R Z6648 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4827 u38 38) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R Z5340 u90 90),Z1614,Z1614⟩,⟨(R Z2638 u52 52),(R (R Z5752 u38 38) u127 127),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3776,Z6978,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4117 u14 14) u127 127),Z7189,(R u1 Z42 1)⟩,⟨Z1051,(R (R Z4957 u14 14) u107 107),Z1051,Z1051⟩,⟨(R u68 Z1853 68),(R Z5453 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2960 121),Z6166,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4455 u117 117),(R Z7527 u28 28),(R u71 Z331 71)⟩,⟨(R u56 Z1202 56),(R (R Z5046 u14 14) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2067,(R (R Z5562 u45 45) u117 117),Z2067,Z2067⟩,⟨Z3321,Z6448,Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z4749 u14 14) u76 76),(R Z7740 u28 28),Z599⟩,⟨Z1475,(R Z5266 u38 38),Z1475,Z1475⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5661 u38 38),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,(R Z6710 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R Z806 u76 76),(R Z4847 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1652,(R (R Z5359 u90 90) u117 117),Z1652,Z1652⟩,⟨Z2661,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2661,Z2661⟩,⟨Z3826,(R Z7007 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4240 u117 117),(R (R Z7255 u28 28) u52 52),(R u68 Z180 68)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4977 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1902,(R (R Z5484 u45 45) u117 117),Z1902,Z1902⟩,⟨(R u57 Z3033 57),Z6240,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4531 u38 38),(R Z7589 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u121 Z1276 121),(R Z5203 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5587 u38 38),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3384,Z6512,Z3384,Z3384⟩⟩,⟨⟨Z649,(R (R Z4786 u76 76) u90 90),Z7772,Z649⟩,⟨(R u126 Z1546 126),(R Z5296 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R Z5691 u48 48),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z6898,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4877 u45 45) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,(R (R Z5839 u48 48) u117 117),Z2738,Z2738⟩,⟨Z3861,Z7040,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4299 u90 90) u117 117),Z7337,Z247⟩,⟨Z1128,(R Z4996 u14 14),Z1128,Z1128⟩,⟨(R Z1974 u110 110),(R Z5510 u38 38),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3115,Z6308,Z3115,Z3115⟩⟩,⟨⟨Z436,(R (R Z4647 u45 45) u127 127),(R Z7632 u52 52),Z436⟩,⟨Z1370,Z5223,Z1370,Z1370⟩,⟨(R u42 Z2246 42),(R (R Z5617 u45 45) u107 107),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3449,(R Z6560 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4806 u48 48) u76 76),(R Z7832 u52 52),(R u7 Z713 7)⟩,⟨Z1574,(R (R Z5318 u90 90) u107 107),Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5727 u38 38) u45 45),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3691,(R Z6944 u52 52),Z3691,Z3691⟩⟩,⟨⟨Z897,(R (R Z4903 u76 76) u127 127),Z897,Z897⟩,⟨(R Z1759 u106 106),(R Z5410 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2832 56),(R (R Z5865 u117 117) u127 127),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z3983 u76 76),(R Z7097 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u14 14),Z7141,(R u65 Z22 65)⟩,⟨(R Z969 u67 67),(R (R (R Z4943 u14 14) u90 90) u107 107),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6108,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4407 u117 117),Z7508,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R (R Z5031 u14 14) u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),(R Z5536 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6400,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4735 u14 14) u76 76) u90 90),(R Z7710 u52 52),Z519⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5249 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2346 u110 110),(R Z5642 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3528,Z6672,Z3528,Z3528⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4832 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5345 u48 48) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R (R Z5794 u45 45) u107 107),Z2645,Z2645⟩,⟨Z3783,Z6986,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4193,(R Z7217 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1072 u117 117),(R Z4961 u14 14),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1858,(R Z5458 u38 38),Z1858,Z1858⟩,⟨(R u121 Z2964 121),Z6184,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4471 u38 38),Z7531,(R u7 Z336 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5052 u14 14) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),(R (R Z5568 u48 48) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3328,Z6460,Z3328,Z3328⟩⟩,⟨⟨(R Z625 u45 45),(R Z4771 u76 76),(R Z7750 u28 28),(R Z625 u45 45)⟩,⟨Z1487,(R Z5280 u107 107),Z1487,Z1487⟩,⟨Z2488,(R Z5674 u107 107),Z2488,Z2488⟩,⟨Z3594,Z6886,Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z4853 u38 38) u76 76),Z811,Z811⟩,⟨Z1656,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1656,Z1656⟩,⟨Z2665,(R (R (R Z5822 u45 45) u48 48) u127 127),Z2665,Z2665⟩,⟨Z3830,Z7018,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4252 u127 127),Z7260,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1106,(R (R Z4982 u14 14) u107 107),Z1106,Z1106⟩,⟨(R Z1921 u117 117),(R (R Z5490 u48 48) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3059 121),(R Z6256 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4548 u38 38),(R Z7593 u28 28),Z387⟩,⟨(R Z1282 u90 90),Z5208,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2194,Z5593,Z2194,Z2194⟩,⟨Z3390,Z6524,Z3390,Z3390⟩⟩,⟨⟨Z680,(R (R (R Z4791 u45 45) u76 76) u90 90),Z7787,Z680⟩,⟨Z1556,Z5301,Z1556,Z1556⟩,⟨(R u57 Z2524 57),(R Z5697 u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3644,Z6905,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4882 u45 45) u76 76) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R (R (R Z5393 u45 45) u90 90) u117 117),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5845 u48 48),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,Z7049,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z4311 u90 90) u127 127),Z7400,(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5001 u14 14) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z5515,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3120,Z6332,Z3120,Z3120⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4660 u48 48) u117 117),(R Z7643 u28 28),(R u42 Z456 42)⟩,⟨Z1375,(R Z5228 u48 48),Z1375,Z1375⟩,⟨(R u42 Z2256 42),(R (R Z5621 u107 107) u117 117),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3472,Z6576,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4812 u76 76) u127 127),(R Z7844 u52 52),(R u7 Z720 7)⟩,⟨Z1582,(R (R Z5323 u90 90) u117 117),Z1582,Z1582⟩,⟨Z2599,(R (R Z5732 u38 38) u48 48),Z2599,Z2599⟩,⟨Z3712,Z6953,Z3712,Z3712⟩⟩,⟨⟨(R Z913 u84 84),(R Z4924 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1764 u106 106),(R (R Z5417 u90 90) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2851,Z6032,Z2851,Z2851⟩,⟨(R Z3996 u76 76),Z7103,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4004 u76 76),(R Z7126 u52 52),(R u1 Z5 1)⟩,⟨(R u20 Z921 20),(R (R Z4930 u14 14) u48 48),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1790,(R Z5424 u48 48),Z1790,Z1790⟩,⟨(R (R Z2877 u117 117) u127 127),Z6052,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,Z4323,(R Z7445 u28 28),Z291⟩,⟨(R u7 Z1146 7),(R (R (R Z5008 u14 14) u38 38) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),(R Z5521 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),Z6352,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4687,(R Z7680 u52 52),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1384,Z5235,Z1384,Z1384⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5627 u45 45),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3505,(R Z6596 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4818 u45 45) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1600,(R (R Z5329 u38 38) u90 90),Z1600,Z1600⟩,⟨Z2610,(R (R Z5739 u38 38) u117 117),Z2610,Z2610⟩,⟨Z3719,Z6965,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4088 u14 14) u107 107),(R Z7165 u52 52),(R u65 Z31 65)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R Z4948 u14 14) u90 90) u117 117),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1845,(R Z5443 u38 38),Z1845,Z1845⟩,⟨(R u121 Z2953 121),Z6128,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4424,Z7517,(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5037 u14 14) u48 48),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2030,(R (R Z5551 u45 45) u107 107),Z2030,Z2030⟩,⟨(R u126 Z3303 126),Z6416,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z4740 u14 14) u38 38) u76 76),Z7729,(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1458,(R Z5254 u117 117),Z1458,Z1458⟩,⟨(R (R Z2425 u45 45) u48 48),(R (R Z5649 u117 117) u127 127),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3564,Z6688,Z3564,Z3564⟩⟩,⟨⟨Z788,(R (R Z4838 u38 38) u76 76),Z788,Z788⟩,⟨Z1641,(R (R Z5351 u90 90) u127 127),Z1641,Z1641⟩,⟨Z2652,(R (R (R Z5801 u48 48) u107 107) u127 127),Z2652,Z2652⟩,⟨Z3801,(R Z6996 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4211 u38 38),Z7239,(R u65 Z68 65)⟩,⟨Z1077,(R Z4967 u14 14),Z1077,Z1077⟩,⟨(R u68 Z1864 68),(R (R Z5474 u48 48) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z3020 57),Z6212,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4509 u127 127),(R Z7544 u52 52),(R u7 Z344 7)⟩,⟨Z1235,(R Z5195 u90 90),Z1235,Z1235⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5576 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3372,Z6480,Z3372,Z3372⟩⟩,⟨⟨Z632,(R (R Z4777 u48 48) u76 76),(R Z7759 u28 28),Z632⟩,⟨Z1498,(R Z5286 u45 45),Z1498,Z1498⟩,⟨Z2500,(R (R Z5680 u45 45) u48 48),Z2500,Z2500⟩,⟨Z3612,(R Z6891 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4869 u48 48) u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5828 u45 45) u117 117),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3839,Z7024,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4264 u90 90),(R Z7281 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R (R Z4987 u14 14) u117 117),Z1112,Z1112⟩,⟨Z1954,(R Z5499 u117 117),Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6280,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4607 u107 107) u117 117),Z7600,(R u65 Z421 65)⟩,⟨Z1341,(R Z5214 u45 45),Z1341,Z1341⟩,⟨Z2209,(R (R Z5600 u38 38) u45 45),Z2209,Z2209⟩,⟨Z3428,(R Z6542 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4797 u76 76) u90 90),(R Z7801 u52 52),(R Z701 u110 110)⟩,⟨Z1562,(R Z5308 u117 117),Z1562,Z1562⟩,⟨(R u121 Z2547 121),(R Z5707 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3654,Z6916,Z3654,Z3654⟩⟩,⟨⟨Z871,(R Z4892 u76 76),Z871,Z871⟩,⟨Z1739,(R (R Z5401 u48 48) u90 90),Z1739,Z1739⟩,⟨Z2825,(R Z5853 u117 117),Z2825,Z2825⟩,⟨Z3882,Z7084,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4035 u76 76) u117 117),(R Z7132 u28 28),(R u1 Z14 1)⟩,⟨Z954,(R Z4935 u14 14),Z954,Z954⟩,⟨(R (R Z1813 u67 67) u107 107),Z5429,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6060,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4377 u38 38),(R Z7459 u52 52),Z295⟩,⟨(R u71 Z1161 71),(R (R Z5023 u14 14) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5526,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3201 126),Z6360,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z500,(R Z4707 u127 127),(R Z7692 u28 28),Z500⟩,⟨Z1390,(R Z5240 u48 48),Z1390,Z1390⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5632 u48 48),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3512,Z6632,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z745 71),(R Z4824 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),(R (R Z5336 u90 90) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,(R (R Z5746 u38 38) u127 127),Z2632,Z2632⟩,⟨Z3756,Z6975,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4108 u14 14) u117 117),Z7175,Z35⟩,⟨Z1044,(R Z4953 u14 14),Z1044,Z1044⟩,⟨Z1850,Z5448,Z1850,Z1850⟩,⟨(R u121 Z2957 121),Z6154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4445,(R Z7523 u28 28),(R u71 Z325 71)⟩,⟨(R u56 Z1197 56),(R Z5042 u14 14),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2057,(R (R Z5559 u45 45) u48 48),Z2057,Z2057⟩,⟨Z3318,Z6436,Z3318,Z3318⟩⟩,⟨⟨Z553,(R (R Z4745 u14 14) u76 76),(R Z7736 u28 28),Z553⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5261 u38 38) u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5657 u38 38),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3570,Z6700,Z3570,Z3570⟩⟩,⟨⟨Z800,(R Z4843 u76 76),Z800,Z800⟩,⟨Z1649,(R (R Z5356 u48 48) u90 90),Z1649,Z1649⟩,⟨Z2658,(R Z5809 u107 107),Z2658,Z2658⟩,⟨Z3809,Z7002,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4231,(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z4972 u14 14) u48 48),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1897 u45 45),(R (R Z5481 u45 45) u48 48),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3030 57),(R Z6228 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4524 u38 38) u45 45),(R Z7568 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),(R (R Z5200 u45 45) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5582 u117 117),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3378,Z6500,Z3378,Z3378⟩⟩,⟨⟨Z644,(R Z4782 u76 76),(R Z7765 u28 28),Z644⟩,⟨(R u126 Z1536 126),(R Z5292 u48 48),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2504 u110 110),(R (R Z5686 u45 45) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3616,Z6895,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4874 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5385 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R (R Z5834 u45 45) u117 117) u127 127),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3858,(R Z7032 u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4288 u48 48) u90 90),(R Z7305 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R (R Z4993 u14 14) u107 107),Z1125,Z1125⟩,⟨Z1966,(R (R Z5505 u117 117) u127 127),Z1966,Z1966⟩,⟨Z3106,Z6296,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z428 65),(R Z4631 u45 45),Z7614,(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5220,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2242,(R (R Z5604 u38 38) u117 117),Z2242,Z2242⟩,⟨Z3443,(R Z6552 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z705,(R Z4801 u76 76),(R Z7825 u52 52),Z705⟩,⟨Z1569,(R Z5314 u90 90),Z1569,Z1569⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z5724 u38 38) u107 107) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z6921,Z3670,Z3670⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4897 u76 76) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1751,(R Z5406 u90 90),Z1751,Z1751⟩,⟨(R u56 Z2829 56),(R (R Z5859 u117 117) u127 127),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3886,Z7088,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4059 u14 14) u90 90),Z7137,(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4939 u14 14) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5434 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u57 Z2945 57),Z6076,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4397,(R Z7488 u52 52),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5028 u14 14) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),(R Z5531 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3208 126),Z6384,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z515,(R (R Z4719 u117 117) u127 127),Z7701,Z515⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨(R Z2342 u110 110),Z5638,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3522,Z6652,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4829 u76 76) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5341 u38 38) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R (R (R Z5789 u45 45) u48 48) u107 107),Z2640,Z2640⟩,⟨Z3778,Z6979,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4119 u14 14) u127 127),(R Z7200 u52 52),(R u1 Z44 1)⟩,⟨Z1054,(R (R Z4958 u14 14) u45 45),Z1054,Z1054⟩,⟨(R u68 Z1854 68),(R (R Z5455 u38 38) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2961 121),Z6168,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4463,(R Z7528 u28 28),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5047 u14 14) u117 117),Z1210,Z1210⟩,⟨Z2069,(R Z5564 u45 45),Z2069,Z2069⟩,⟨Z3322,Z6450,Z3322,Z3322⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4750 u14 14) u76 76) u127 127),(R Z7741 u28 28),(R Z620 u14 14)⟩,⟨Z1476,(R (R Z5267 u38 38) u127 127),Z1476,Z1476⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5662 u38 38) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3589,(R Z6712 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4848 u76 76) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1653,(R Z5361 u90 90),Z1653,Z1653⟩,⟨Z2662,(R (R Z5817 u45 45) u48 48),Z2662,Z2662⟩,⟨Z3827,Z7009,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4247,(R Z7256 u28 28),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4978 u14 14) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1908,(R Z5486 u45 45),Z1908,Z1908⟩,⟨(R u57 Z3034 57),Z6244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4535 u38 38),(R Z7590 u28 28),(R u71 Z368 71)⟩,⟨(R u121 Z1277 121),(R (R Z5204 u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2151 42),(R Z5589 u107 107),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3385,Z6516,Z3385,Z3385⟩⟩,⟨⟨Z650,(R (R Z4787 u76 76) u90 90),(R Z7774 u52 52),Z650⟩,⟨Z1553,(R (R Z5297 u48 48) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R (R Z5692 u48 48) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R Z6899 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4878 u45 45) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5841 u48 48),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3862,Z7042,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4300 u90 90) u117 117),Z7339,(R Z268 u14 14)⟩,⟨Z1129,(R Z4997 u14 14),Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z5512 u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3117,(R Z6312 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z440,(R Z4652 u48 48),(R Z7633 u28 28),Z440⟩,⟨Z1372,(R Z5224 u38 38),Z1372,Z1372⟩,⟨Z2250,(R (R Z5618 u48 48) u107 107),Z2250,Z2250⟩,⟨Z3469,(R (R Z6562 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R Z4808 u76 76),(R Z7835 u52 52),(R u7 Z714 7)⟩,⟨Z1579,(R (R Z5319 u45 45) u90 90),Z1579,Z1579⟩,⟨Z2590,(R (R (R Z5728 u38 38) u45 45) u117 117),Z2590,Z2590⟩,⟨Z3692,Z6948,Z3692,Z3692⟩⟩,⟨⟨Z909,(R (R Z4921 u14 14) u90 90),Z909,Z909⟩,⟨(R Z1760 u106 106),(R (R Z5411 u90 90) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2834 56),(R Z5868 u127 127),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7098,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4071 u14 14),(R Z7143 u52 52),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1823,Z5438,Z1823,Z1823⟩,⟨(R u121 Z2949 121),Z6114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4408 u117 117),(R Z7510 u52 52),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),(R Z5537 u38 38),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6404,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4736 u14 14) u76 76),Z7711,Z531⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5250 u45 45),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z5643 u117 117),Z2401,Z2401⟩,⟨Z3530,Z6674,Z3530,Z3530⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4833 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1635,(R Z5346 u90 90),Z1635,Z1635⟩,⟨Z2646,(R (R (R Z5795 u45 45) u107 107) u127 127),Z2646,Z2646⟩,⟨Z3784,Z6988,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4195,Z7218,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1073 u117 117),(R (R Z4962 u14 14) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u68 Z1859 68),(R (R Z5460 u38 38) u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6188,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4472 u38 38),Z7532,(R u7 Z337 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5053 u14 14) u117 117) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5570 u48 48),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3333,Z6468,Z3333,Z3333⟩⟩,⟨⟨Z626,(R Z4772 u76 76),(R Z7751 u28 28),Z626⟩,⟨Z1490,(R (R Z5281 u107 107) u117 117),Z1490,Z1490⟩,⟨Z2489,(R Z5675 u107 107),Z2489,Z2489⟩,⟨Z3596,Z6887,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4855 u38 38) u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1657,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1657,Z1657⟩,⟨Z2694,(R Z5823 u45 45),Z2694,Z2694⟩,⟨Z3832,Z7019,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4259 u90 90),Z7261,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1107,(R (R Z4983 u14 14) u45 45),Z1107,Z1107⟩,⟨(R Z1922 u117 117),(R Z5492 u48 48),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6260,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4549 u38 38) u127 127),(R Z7594 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5209,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z5594 u117 117),Z2196,Z2196⟩,⟨Z3415,(R Z6526 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z683,(R (R (R Z4792 u48 48) u76 76) u90 90),(R Z7789 u52 52),Z683⟩,⟨Z1557,(R Z5302 u127 127),Z1557,Z1557⟩,⟨(R u57 Z2525 57),(R Z5698 u117 117),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3645,Z6908,Z3645,Z3645⟩⟩,⟨⟨Z859,(R (R Z4883 u48 48) u76 76),Z859,Z859⟩,⟨(R u42 Z1720 42),(R (R Z5395 u45 45) u90 90),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u126 Z2815 126),(R (R Z5846 u48 48) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,(R Z7051 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4312 u90 90) u127 127),(R Z7413 u28 28),Z287⟩,⟨(R u7 Z1139 7),(R (R (R Z5004 u14 14) u38 38) u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z5516,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3121,Z6340,Z3121,Z3121⟩⟩,⟨⟨(R Z461 u14 14),(R Z4668 u48 48),(R (R Z7650 u28 28) u52 52),(R Z461 u14 14)⟩,⟨Z1376,Z5229,Z1376,Z1376⟩,⟨(R u42 Z2257 42),(R Z5623 u107 107),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3475,Z6580,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),(R Z4813 u76 76),Z7845,(R u7 Z722 7)⟩,⟨Z1584,(R Z5325 u90 90),Z1584,Z1584⟩,⟨Z2602,(R (R Z5733 u38 38) u48 48),Z2602,Z2602⟩,⟨Z3713,Z6955,Z3713,Z3713⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4925 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1765,Z5419,Z1765,Z1765⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6036,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z3997 u76 76),Z7107,(R Z3997 u76 76),(R Z3997 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4007 u38 38) u76 76),(R Z7128 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z924 20),(R Z4931 u14 14),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1791,Z5425,Z1791,Z1791⟩,⟨(R u56 Z2888 56),Z6054,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z292,(R Z4340 u45 45),(R Z7446 u28 28),Z292⟩,⟨(R u7 Z1148 7),(R (R Z5010 u14 14) u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),(R Z5523 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z6354,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4691 u127 127),(R Z7688 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨Z1387,(R Z5236 u38 38),Z1387,Z1387⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z5628 u45 45) u117 117),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3508,Z6598,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z739 71),(R Z4820 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u127 127),(R (R Z5332 u45 45) u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2611,(R Z5741 u38 38),Z2611,Z2611⟩,⟨Z3722,Z6968,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4099 u14 14),(R Z7168 u52 52),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4950 u14 14) u90 90),Z1023,Z1023⟩,⟨Z1846,(R Z5445 u107 107),Z1846,Z1846⟩,⟨(R u121 Z2954 121),(R Z6130 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4427 u38 38),Z7518,(R u71 Z321 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2036 56),(R (R Z5552 u48 48) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3306 126),Z6424,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z4742 u14 14) u76 76) u107 107),(R Z7732 u52 52),(R (R Z545 u67 67) u107 107)⟩,⟨Z1461,Z5256,Z1461,Z1461⟩,⟨(R Z2426 u48 48),(R Z5652 u127 127),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3566,(R Z6694 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z794,(R (R Z4840 u76 76) u107 107),Z794,Z794⟩,⟨Z1642,(R (R Z5352 u38 38) u90 90),Z1642,Z1642⟩,⟨Z2655,(R Z5802 u107 107),Z2655,Z2655⟩,⟨Z3803,(R Z6997 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4221 u45 45),(R Z7246 u52 52),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z4968 u14 14) u38 38),Z1079,Z1079⟩,⟨Z1865,(R Z5475 u107 107),Z1865,Z1865⟩,⟨(R u57 Z3021 57),Z6216,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4511 u127 127),(R Z7550 u52 52),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1239 57),(R Z5196 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z5577 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z6484,Z3373,Z3373⟩⟩,⟨⟨Z635,(R Z4778 u76 76),(R (R Z7761 u28 28) u52 52),Z635⟩,⟨Z1499,(R (R Z5288 u45 45) u117 117),Z1499,Z1499⟩,⟨(R Z2501 u110 110),(R Z5681 u45 45),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3613,Z6892,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4870 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1678 1),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z5830 u45 45),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3840,(R Z7025 u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4265 u90 90),(R Z7285 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z4989 u14 14),Z1114,Z1114⟩,⟨Z1957,Z5501,Z1957,Z1957⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6284,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4619 u107 107) u127 127),Z7601,(R u65 Z422 65)⟩,⟨Z1358,(R Z5215 u48 48),Z1358,Z1358⟩,⟨Z2210,(R (R Z5601 u38 38) u48 48),Z2210,Z2210⟩,⟨Z3430,(R Z6544 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4798 u76 76) u90 90) u127 127),(R Z7810 u52 52),(R Z702 u110 110)⟩,⟨Z1563,(R (R Z5309 u117 117) u127 127),Z1563,Z1563⟩,⟨(R u121 Z2548 121),(R (R Z5720 u38 38) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,Z6918,Z3663,Z3663⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4893 u76 76) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1741,(R (R (R Z5402 u48 48) u90 90) u127 127),Z1741,Z1741⟩,⟨(R u56 Z2826 56),Z5855,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3883,(R Z7085 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4036 u76 76) u117 117),(R Z7134 u28 28),(R u1 Z15 1)⟩,⟨Z958,(R (R Z4936 u14 14) u127 127),Z958,Z958⟩,⟨(R Z1814 u67 67),(R Z5430 u127 127),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6062 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z296,(R Z4379 u38 38),(R Z7472 u52 52),Z296⟩,⟨(R u71 Z1163 71),(R (R Z5024 u14 14) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z5527,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3203 126),Z6368,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z503,(R Z4713 u117 117),(R Z7693 u28 28),Z503⟩,⟨Z1391,Z5241,Z1391,Z1391⟩,⟨Z2332,(R (R Z5634 u48 48) u117 117),Z2332,Z2332⟩,⟨Z3515,Z6636,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4825 u76 76) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),(R Z5338 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2634 u52 52),(R (R Z5748 u38 38) u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,Z6976,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4113 u14 14),Z7176,(R u1 Z40 1)⟩,⟨Z1046,(R Z4954 u14 14),Z1046,Z1046⟩,⟨(R u68 Z1851 68),(R Z5450 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2958 121),(R Z6162 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4447,(R Z7524 u28 28),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5043 u14 14) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2058,(R Z5560 u45 45),Z2058,Z2058⟩,⟨Z3319,Z6440,Z3319,Z3319⟩⟩,⟨⟨Z559,(R (R Z4746 u14 14) u76 76),(R Z7737 u28 28),Z559⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5262 u38 38),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5658 u38 38),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3572,(R Z6702 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z804,(R Z4844 u76 76),Z804,Z804⟩,⟨Z1650,(R Z5357 u90 90),Z1650,Z1650⟩,⟨Z2659,(R (R Z5810 u107 107) u127 127),Z2659,Z2659⟩,⟨Z3823,Z7003,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4235,(R Z7252 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4973 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1898,(R Z5482 u45 45),Z1898,Z1898⟩,⟨(R u57 Z3031 57),Z6232,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4528 u38 38) u48 48),(R Z7578 u28 28),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5201 u48 48) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5583 u117 117) u127 127),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3380,Z6504,Z3380,Z3380⟩⟩,⟨⟨Z646,(R (R Z4783 u76 76) u127 127),(R Z7767 u28 28),Z646⟩,⟨(R u126 Z1541 126),(R Z5293 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2506 u110 110),(R Z5687 u48 48),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3617,Z6896,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,(R (R Z5837 u45 45) u127 127),Z2732,Z2732⟩,⟨Z3859,Z7035,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4295 u90 90),(R Z7322 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R (R Z4994 u14 14) u45 45),Z1126,Z1126⟩,⟨(R Z1971 u110 110),(R Z5508 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3107,Z6300,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4635 u45 45) u117 117),Z7623,(R u65 Z430 65)⟩,⟨Z1368,(R Z5221 u127 127),Z1368,Z1368⟩,⟨(R u42 Z2244 42),(R Z5606 u38 38),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3446,(R Z6554 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4804 u76 76) u107 107),(R Z7828 u52 52),(R u7 Z707 7)⟩,⟨Z1571,(R Z5315 u90 90),Z1571,Z1571⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z5725 u38 38) u45 45) u48 48),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3689,Z6926,Z3689,Z3689⟩⟩,⟨⟨Z882,(R (R Z4899 u76 76) u117 117),Z882,Z882⟩,⟨Z1754,(R (R Z5407 u90 90) u127 127),Z1754,Z1754⟩,⟨(R u56 Z2830 56),(R Z5862 u127 127),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R (R Z3973 u14 14) u76 76),Z7090,(R (R Z3973 u14 14) u76 76),(R (R Z3973 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4060 u14 14) u90 90),Z7138,(R u65 Z20 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4940 u14 14) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1818,(R Z5435 u45 45),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z6080,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4399,(R Z7491 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R (R Z5534 u38 38) u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6386,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z517,(R Z4731 u127 127),(R Z7703 u52 52),Z517⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5246 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2344 u110 110),(R Z5639 u117 117),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩,⟨⟨Z758,(R (R Z4830 u45 45) u76 76),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5343 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,(R (R Z5790 u45 45) u107 107),Z2643,Z2643⟩,⟨Z3780,(R Z6980 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4120 u14 14) u127 127),Z7206,(R u1 Z45 1)⟩,⟨Z1060,(R (R Z4959 u14 14) u48 48),Z1060,Z1060⟩,⟨Z1855,(R (R Z5456 u38 38) u45 45),Z1855,Z1855⟩,⟨(R u121 Z2962 121),Z6172,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4467 u127 127),(R (R Z7529 u28 28) u52 52),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1222,(R Z5049 u14 14),Z1222,Z1222⟩,⟨Z2071,(R (R Z5565 u45 45) u127 127),Z2071,Z2071⟩,⟨Z3324,Z6452,Z3324,Z3324⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4768 u76 76) u90 90),(R (R Z7746 u28 28) u52 52),(R (R Z621 u14 14) u45 45)⟩,⟨Z1484,(R (R Z5277 u45 45) u107 107),Z1484,Z1484⟩,⟨Z2485,(R (R Z5672 u45 45) u107 107),Z2485,Z2485⟩,⟨Z3591,Z6884,Z3591,Z3591⟩⟩,⟨⟨(R Z809 u76 76),(R (R (R Z4851 u38 38) u45 45) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1654,(R (R Z5362 u90 90) u127 127),Z1654,Z1654⟩,⟨Z2663,(R (R (R Z5819 u45 45) u48 48) u117 117),Z2663,Z2663⟩,⟨Z3828,Z7016,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4248,Z7257,(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1103,(R Z4979 u14 14),Z1103,Z1103⟩,⟨Z1919,(R (R Z5487 u45 45) u127 127),Z1919,Z1919⟩,⟨(R u121 Z3046 121),Z6248,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4539 u38 38) u117 117),(R Z7591 u28 28),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5206 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5590 u45 45),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3386,Z6518,Z3386,Z3386⟩⟩,⟨⟨Z651,(R (R (R Z4788 u38 38) u76 76) u90 90),Z7778,Z651⟩,⟨Z1554,Z5298,Z1554,Z1554⟩,⟨(R u57 Z2515 57),(R Z5694 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,Z6900,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4879 u45 45) u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5391 u45 45) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5842 u48 48) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3863,(R Z7043 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4307 u90 90),(R Z7358 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z4998 u14 14) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),(R Z5513 u45 45),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3118,Z6316,Z3118,Z3118⟩⟩,⟨⟨(R u42 Z444 42),(R Z4655 u48 48),Z7639,(R u42 Z444 42)⟩,⟨Z1373,(R Z5226 u107 107),Z1373,Z1373⟩,⟨Z2251,(R Z5619 u107 107),Z2251,Z2251⟩,⟨Z3470,(R (R Z6564 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4809 u76 76) u117 117),(R Z7838 u52 52),(R u7 Z716 7)⟩,⟨Z1580,(R (R Z5320 u48 48) u90 90),Z1580,Z1580⟩,⟨Z2593,(R (R Z5730 u38 38) u45 45),Z2593,Z2593⟩,⟨Z3696,(R Z6949 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4922 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1762 u106 106),(R (R Z5413 u90 90) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2836,(R (R Z5871 u117 117) u127 127),Z2836,Z2836⟩,⟨(R Z3993 u76 76),Z7099,(R Z3993 u76 76),(R Z3993 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4073 u14 14),Z7148,(R u65 Z28 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R Z4945 u14 14) u48 48) u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1829,(R Z5439 u117 117),Z1829,Z1829⟩,⟨(R u121 Z2950 121),Z6116,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z311 7),Z4413,(R Z7512 u28 28),(R u7 Z311 7)⟩,⟨Z1177,(R (R Z5034 u14 14) u45 45),Z1177,Z1177⟩,⟨(R u71 Z2022 71),(R (R Z5538 u38 38) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6408,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4737 u14 14) u76 76),(R Z7716 u52 52),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5251 u48 48),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2418,Z5645,Z2418,Z2418⟩,⟨Z3531,Z6680,Z3531,Z3531⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4834 u76 76) u117 117),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1637,(R Z5347 u90 90),Z1637,Z1637⟩,⟨Z2647,(R (R Z5796 u48 48) u107 107),Z2647,Z2647⟩,⟨Z3786,(R Z6990 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4197,Z7226,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1074 u117 117),(R Z4964 u14 14),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u68 Z1860 68),(R Z5462 u38 38),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6196 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4477 u107 107),Z7534,(R u7 Z338 7)⟩,⟨(R Z1232 u120 120),(R (R Z5056 u14 14) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R (R Z5571 u48 48) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3335,Z6472,Z3335,Z3335⟩⟩,⟨⟨Z628,(R (R Z4773 u38 38) u76 76),(R (R Z7752 u28 28) u52 52),Z628⟩,⟨Z1495,(R Z5283 u107 107),Z1495,Z1495⟩,⟨Z2490,(R (R Z5676 u107 107) u117 117),Z2490,Z2490⟩,⟨Z3609,Z6888,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4857 u38 38) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,(R (R Z5367 u38 38) u90 90),Z1658,Z1658⟩,⟨Z2695,(R (R Z5824 u45 45) u117 117),Z2695,Z2695⟩,⟨Z3833,Z7021,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4260 u90 90),(R Z7263 u52 52),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1108,(R (R Z4984 u14 14) u48 48),Z1108,Z1108⟩,⟨(R Z1923 u117 117),(R (R Z5493 u48 48) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3071,Z6268,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4595 u48 48) u107 107),(R (R Z7595 u28 28) u52 52),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5210,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z5596,Z2198,Z2198⟩,⟨Z3422,Z6532,Z3422,Z3422⟩⟩,⟨⟨Z689,(R (R Z4793 u76 76) u90 90),Z7791,Z689⟩,⟨Z1558,(R Z5303 u117 117),Z1558,Z1558⟩,⟨(R u121 Z2535 121),(R Z5701 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z6910,Z3647,Z3647⟩⟩,⟨⟨Z864,(R (R Z4887 u48 48) u76 76),Z864,Z864⟩,⟨(R u42 Z1726 42),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u126 Z2816 126),(R (R Z5848 u48 48) u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,Z7068,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z288,Z4317,Z7435,Z288⟩,⟨(R u7 Z1141 7),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z5517 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3123,(R Z6342 u52 52),Z3123,Z3123⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4671 u48 48) u127 127),Z7661,(R (R Z487 u76 76) u90 90)⟩,⟨Z1377,(R Z5231 u117 117),Z1377,Z1377⟩,⟨(R u42 Z2258 42),(R (R Z5624 u107 107) u127 127),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R Z4814 u76 76),(R Z7848 u52 52),(R u7 Z723 7)⟩,⟨Z1585,(R (R Z5326 u90 90) u127 127),Z1585,Z1585⟩,⟨Z2605,(R (R (R Z5734 u38 38) u48 48) u117 117),Z2605,Z2605⟩,⟨Z3715,(R Z6957 u52 52),Z3715,Z3715⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4926 u14 14) u38 38),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1773,(R Z5420 u38 38),Z1773,Z1773⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6040,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z3999 u76 76),Z7112,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4027 u76 76),(R Z7129 u28 28),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),(R Z4932 u14 14),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1794,Z5426,Z1794,Z1794⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6056,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z293,Z4363,(R Z7448 u28 28),Z293⟩,⟨(R u7 Z1149 7),(R (R (R Z5011 u14 14) u38 38) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),(R Z5524 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3199 126),Z6356,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4695 u117 117),(R Z7689 u28 28),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1388,(R Z5238 u107 107),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5630 u45 45),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3509,Z6600,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z740 71),(R Z4821 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u127 127),(R (R Z5333 u48 48) u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2612,(R (R Z5742 u38 38) u127 127),Z2612,Z2612⟩,⟨Z3752,(R Z6972 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4103 u14 14),Z7169,(R u65 Z33 65)⟩,⟨Z1032,(R (R (R Z4951 u14 14) u90 90) u127 127),Z1032,Z1032⟩,⟨Z1847,(R Z5446 u45 45),Z1847,Z1847⟩,⟨(R u121 Z2955 121),(R Z6132 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4435 u107 107),(R Z7520 u52 52),(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),(R (R Z5040 u14 14) u48 48),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2049 56),(R Z5554 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6428,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z547,(R (R (R Z4743 u14 14) u45 45) u76 76),(R Z7733 u28 28),Z547⟩,⟨Z1464,(R Z5257 u127 127),Z1464,Z1464⟩,⟨Z2429,(R (R Z5654 u38 38) u107 107),Z2429,Z2429⟩,⟨Z3568,(R Z6696 u52 52),Z3568,Z3568⟩⟩,⟨⟨Z798,(R (R Z4841 u45 45) u76 76),Z798,Z798⟩,⟨Z1643,(R (R Z5354 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2656,(R Z5805 u107 107),Z2656,Z2656⟩,⟨Z3805,(R (R Z6999 u28 28) u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4223 u45 45),(R Z7248 u28 28),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z4970 u14 14) u107 107),Z1082,Z1082⟩,⟨Z1871,(R Z5479 u107 107),Z1871,Z1871⟩,⟨(R u57 Z3022 57),Z6224,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4519 u38 38) u107 107),(R Z7559 u52 52),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R (R Z5197 u38 38) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5579,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z6492,Z3375,Z3375⟩⟩,⟨⟨Z637,(R Z4779 u76 76),(R Z7762 u28 28),Z637⟩,⟨(R u126 Z1530 126),(R Z5290 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2502 u110 110),(R (R Z5683 u45 45) u117 117),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3614,Z6893,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4871 u76 76) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1689 65),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u84 84),(R (R Z5831 u45 45) u127 127),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3841,Z7026,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4271 u38 38) u90 90),(R Z7290 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R (R Z4990 u14 14) u127 127),Z1123,Z1123⟩,⟨Z1960,(R Z5502 u127 127),Z1960,Z1960⟩,⟨Z3102,(R Z6288 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4624 u45 45) u48 48),(R Z7603 u52 52),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5216,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,(R Z5602 u38 38),Z2212,Z2212⟩,⟨Z3434,(R Z6548 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z703 u110 110),(R Z4799 u76 76),(R Z7813 u52 52),(R Z703 u110 110)⟩,⟨Z1566,(R Z5312 u127 127),Z1566,Z1566⟩,⟨(R Z2556 u117 117),(R (R (R Z5721 u38 38) u107 107) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,Z6919,Z3666,Z3666⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4894 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1744,(R Z5403 u90 90),Z1744,Z1744⟩,⟨(R u56 Z2827 56),(R Z5856 u127 127),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3884,Z7086,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4041 u76 76),(R (R Z7135 u28 28) u52 52),(R u1 Z16 1)⟩,⟨Z961,(R (R Z4937 u14 14) u90 90),Z961,Z961⟩,⟨(R (R Z1815 u67 67) u107 107),Z5431,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z2939 57),(R Z6064 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,(R Z4387 u107 107),(R Z7481 u52 52),Z297⟩,⟨(R u71 Z1165 71),(R (R (R Z5025 u14 14) u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),(R Z5528 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3204 126),Z6376,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z512,(R Z4715 u117 117),(R (R Z7695 u28 28) u52 52),Z512⟩,⟨Z1392,Z5242,Z1392,Z1392⟩,⟨Z2336,(R Z5636 u48 48),Z2336,Z2336⟩,⟨Z3519,Z6644,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R Z4826 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R Z5339 u90 90) u127 127),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R (R (R Z5749 u38 38) u117 117) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3775,Z6977,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4115 u14 14),(R Z7186 u52 52),(R u1 Z41 1)⟩,⟨Z1049,(R (R Z4955 u14 14) u38 38),Z1049,Z1049⟩,⟨Z1852,Z5452,Z1852,Z1852⟩,⟨(R u121 Z2959 121),(R Z6164 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4451,(R Z7526 u28 28),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5045 u14 14),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2061,(R Z5561 u45 45),Z2061,Z2061⟩,⟨Z3320,(R Z6444 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R (R Z4747 u14 14) u76 76) u117 117),(R (R Z7739 u28 28) u52 52),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5264 u38 38) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2451 u127 127),(R (R Z5659 u38 38) u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3574,Z6708,Z3574,Z3574⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4845 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1651,(R Z5358 u90 90),Z1651,Z1651⟩,⟨Z2660,(R (R Z5812 u107 107) u117 117),Z2660,Z2660⟩,⟨Z3824,Z7005,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4239 u117 117),(R Z7253 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4975 u14 14) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,(R Z5483 u45 45),Z1899,Z1899⟩,⟨(R u57 Z3032 57),Z6236,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4529 u38 38),(R Z7588 u28 28),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u121 Z1274 121),(R Z5202 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5586 u127 127),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3382,Z6508,Z3382,Z3382⟩⟩,⟨⟨Z647,(R (R Z4785 u76 76) u90 90),(R (R Z7768 u28 28) u52 52),Z647⟩,⟨(R u126 Z1542 126),(R (R Z5294 u48 48) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R (R Z5689 u48 48) u117 117),Z2507,Z2507⟩,⟨Z3619,Z6897,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4876 u45 45) u48 48) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,(R Z5838 u48 48),Z2735,Z2735⟩,⟨Z3860,Z7039,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4297 u90 90) u117 117),Z7336,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R (R Z4995 u14 14) u48 48),Z1127,Z1127⟩,⟨(R Z1972 u110 110),Z5509,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3114,Z6304,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z431 65),(R Z4643 u45 45),Z7629,(R u65 Z431 65)⟩,⟨Z1369,Z5222,Z1369,Z1369⟩,⟨(R u42 Z2245 42),(R (R Z5607 u38 38) u127 127),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3447,(R Z6556 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4805 u45 45) u76 76),Z7829,(R u7 Z710 7)⟩,⟨Z1572,(R (R Z5316 u38 38) u90 90),Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5726 u38 38) u45 45),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3690,Z6931,Z3690,Z3690⟩⟩,⟨⟨Z883,(R (R (R Z4900 u76 76) u117 117) u127 127),Z883,Z883⟩,⟨Z1757,(R (R Z5408 u90 90) u117 117),Z1757,Z1757⟩,⟨(R u56 Z2831 56),(R Z5864 u117 117),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R (R Z3975 u14 14) u76 76),Z7091,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4067 u14 14),Z7140,(R u65 Z21 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z4941 u14 14) u38 38) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1819,(R Z5436 u48 48),Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z6100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4403,(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z5030 u14 14) u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R (R Z5535 u38 38) u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3231,(R Z6394 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z518,(R (R Z4734 u14 14) u76 76),Z7708,Z518⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5247 u38 38),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u110 110),Z5641,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3527,Z6664,Z3527,Z3527⟩⟩,⟨⟨Z775,(R (R Z4831 u48 48) u76 76),Z775,Z775⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5344 u45 45) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2644,(R (R (R Z5792 u45 45) u107 107) u117 117),Z2644,Z2644⟩,⟨Z3782,(R Z6982 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4191 u90 90),Z7214,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z4960 u14 14),Z1070,Z1070⟩,⟨(R u68 Z1857 68),(R (R Z5457 u38 38) u48 48),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2963 121),Z6176,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4469 u38 38),(R Z7530 u28 28),Z334⟩,⟨(R Z1229 u84 84),(R (R Z5050 u14 14) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2074,(R Z5566 u48 48),Z2074,Z2074⟩,⟨Z3326,(R Z6456 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z4770 u76 76),(R Z7747 u28 28),(R (R Z623 u14 14) u45 45)⟩,⟨Z1485,(R Z5279 u107 107),Z1485,Z1485⟩,⟨Z2487,(R (R Z5673 u48 48) u107 107),Z2487,Z2487⟩,⟨Z3593,Z6885,Z3593,Z3593⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4852 u38 38) u48 48) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1655,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1655,Z1655⟩,⟨Z2664,(R (R Z5821 u45 45) u48 48),Z2664,Z2664⟩,⟨Z3829,Z7017,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4251 u127 127),Z7258,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1105,(R (R Z4980 u14 14) u38 38),Z1105,Z1105⟩,⟨(R Z1920 u117 117),(R Z5488 u48 48),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3048 121),Z6252,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4547 u38 38),(R Z7592 u28 28),(R u71 Z370 71)⟩,⟨(R u121 Z1280 121),(R (R Z5207 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u42 Z2160 42) u58 58),Z5592,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3388,Z6520,Z3388,Z3388⟩⟩,⟨⟨Z679,(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7780 u52 52),Z679⟩,⟨Z1555,(R Z5299 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z5696,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z6904,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4881 u45 45) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5392 u45 45) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z5843 u48 48) u117 117),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3864,Z7044,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4309 u90 90) u127 127),(R Z7368 u52 52),(R Z270 u38 38)⟩,⟨(R u7 Z1135 7),(R Z5000 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5514 u48 48),Z1977,Z1977⟩,⟨Z3119,Z6328,Z3119,Z3119⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4659 u48 48) u117 117),(R Z7641 u52 52),(R u42 Z450 42)⟩,⟨Z1374,(R Z5227 u45 45),Z1374,Z1374⟩,⟨Z2252,(R Z5620 u107 107),Z2252,Z2252⟩,⟨Z3471,(R Z6568 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z4811 u76 76),Z7839,(R u7 Z719 7)⟩,⟨Z1581,(R Z5321 u90 90),Z1581,Z1581⟩,⟨Z2596,(R (R (R Z5731 u38 38) u45 45) u127 127),Z2596,Z2596⟩,⟨Z3708,Z6950,Z3708,Z3708⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4923 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1763 u106 106),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2839,Z6030,Z2839,Z2839⟩,⟨(R Z3995 u76 76),Z7102,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4076 u14 14),(R Z7150 u52 52),(R u65 Z29 65)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R Z4946 u14 14) u90 90),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5441,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u121 Z2951 121),Z6120,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,Z7514,(R u7 Z317 7)⟩,⟨Z1182,(R (R (R Z5035 u14 14) u45 45) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z5540 u38 38),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6410 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4738 u14 14) u76 76),(R Z7725 u52 52),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5252,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2420,(R Z5646 u127 127),Z2420,Z2420⟩,⟨Z3534,(R Z6682 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4836 u76 76),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1638,(R (R Z5348 u90 90) u117 117),Z1638,Z1638⟩,⟨Z2649,(R (R (R Z5798 u48 48) u107 107) u117 117),Z2649,Z2649⟩,⟨Z3787,(R Z6992 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,(R Z7236 u52 52),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),(R (R Z4965 u14 14) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u68 Z1862 68),(R (R Z5463 u38 38) u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z3018,Z6200,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R Z4479 u107 107),Z7535,(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5193 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5573 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3337,Z6476,Z3337,Z3337⟩⟩,⟨⟨Z629,(R (R Z4775 u76 76) u107 107),(R Z7753 u28 28),Z629⟩,⟨Z1496,(R (R Z5284 u107 107) u127 127),Z1496,Z1496⟩,⟨Z2498,(R Z5678 u107 107),Z2498,Z2498⟩,⟨Z3610,Z6889,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4858 u38 38) u76 76) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5369 u38 38) u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,(R Z5826 u45 45),Z2700,Z2700⟩,⟨Z3835,Z7022,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z194,(R Z4261 u90 90),(R Z7270 u52 52),Z194⟩,⟨Z1109,(R Z4985 u14 14),Z1109,Z1109⟩,⟨Z1951,Z5497,Z1951,Z1951⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6272,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4599 u107 107),(R Z7596 u28 28),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5211 u38 38),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2200,(R Z5597 u127 127),Z2200,Z2200⟩,⟨Z3425,(R Z6536 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z692,(R (R Z4794 u76 76) u90 90),(R Z7792 u52 52),Z692⟩,⟨Z1559,Z5305,Z1559,Z1559⟩,⟨(R u121 Z2541 121),(R Z5703 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z6911,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z866 20),(R Z4889 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u42 Z1732 42),(R (R Z5397 u48 48) u90 90),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u126 Z2818 126),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3880,(R Z7080 u52 52),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z289,Z4319,(R Z7442 u52 52),Z289⟩,⟨(R u7 Z1143 7),(R (R Z5006 u14 14) u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z5519,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6344 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4675,(R Z7671 u52 52),(R (R Z488 u76 76) u106 106)⟩,⟨Z1379,Z5233,Z1379,Z1379⟩,⟨Z2262,(R (R Z5625 u45 45) u48 48),Z2262,Z2262⟩,⟨Z3501,Z6592,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4815 u38 38) u76 76),(R Z7849 u52 52),(R u7 Z725 7)⟩,⟨Z1590,(R Z5327 u90 90),Z1590,Z1590⟩,⟨Z2607,(R (R Z5736 u38 38) u48 48),Z2607,Z2607⟩,⟨Z3716,(R Z6961 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4928 u14 14) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1787,(R Z5422 u107 107),Z1787,Z1787⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6046,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4001 u76 76),Z7119,(R Z4001 u76 76),(R Z4001 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37402 ok37402)
