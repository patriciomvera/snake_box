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
private def s29615 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105557411659787) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 981886984891351084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044953874296258756) (lf 16442900502) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1108019663920054450) (lf 8191246178216592326704) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7527046286980976582794) (lf 14631403531) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1053952271081603124) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 122055857782806) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211543)) (node (node (lf 100065692762246) (lf 125351036878872) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414164371814629402) (lf 8486529194683838267446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025179345) (lf 122059079008326) (lf 123710025179345) (lf 123710025179345)) (lf 3244363)) (node (node (lf 1297071879269629968) (lf 864791194482769974) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 4765294659) (lf 1026930672914841672) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 891813891356016662) (lf 136904835915977) (lf 136904835915977)) (lf 94560952975371))) (node (node (node (lf 1335443) (lf 864791193073483830) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 123158993928236) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 1103512761730449446) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2039929) (lf 127557308973136) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 128657491050507) (lf 1433759) (lf 1433759)) (node (lf 105564995960976) (lf 126458467762228) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 93469494558756) (lf 52232775720983) (lf 52232775720983)) (lf 3326247)) (node (node (lf 102814874558611) (lf 1053947873035026456) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 123158994042938) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 7969732107153134878732) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 2886000675) (lf 119859653607488) (lf 2886000675) (lf 2886000675)) (node (lf 6778593349) (lf 15034056790) (lf 6778593349) (lf 6778593349)) (node (lf 131407411962059) (lf 999900282681540634) (lf 131407411962059) (lf 131407411962059)) (lf 14630838296))) (node (node (node (lf 882795696851353733) (lf 123157785665594) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 103915728511141) (lf 8486529189186280128556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 118756651761676) (lf 1695823) (lf 1695823)) (node (lf 16577847519) (lf 1044957173300052048) (lf 16577847519) (lf 16577847519))) (node (node (lf 14027202705) (lf 1117019160754192486) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 8412553067204515938358) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 15570616358) (lf 8120901705) (lf 8120901705)) (lf 3391797)) (node (node (lf 103914654638229) (lf 15034171416) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405471) (lf 981894682815037504) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474179749) (lf 6051207677487115059220) (lf 128108474179749) (lf 128108474179749)) (lf 3408241)) (node (node (lf 3557138469) (lf 126454307012694) (lf 3557138469) (lf 3557138469)) (node (lf 56629748359235) (lf 125358956118102) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960551) (lf 7969786163542802956324) (lf 7449960551) (lf 7449960551)) (lf 102265050841099))) (node (node (node (lf 1663115) (lf 1053947874981527616) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 123157785034804) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 122055723565076) (lf 16040714439) (lf 16040714439)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 864785690750451736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1053954475205410870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489244826) (lf 13289062470) (lf 122060489244826) (lf 122060489244826)) (lf 3309887)) (node (node (lf 4228112407) (lf 123156846313516) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 1117012567241195584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726957799) (lf 999900282278887444) (lf 135805726957799) (lf 135805726957799)) (lf 3506553)) (node (node (lf 6912663591) (lf 112161729183788) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 1053967671760863332) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 1071984265803972646) (lf 974947) (lf 974947)) (lf 837764092583575563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5771788299) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 981890283426283564) (lf 129204227498147) (lf 129204227498147)) (node (lf 1486230763019452426) (lf 16443113520) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8121147495) (lf 1071984266475061296) (lf 8121147495) (lf 8121147495))) (node (node (lf 81605370723245044590002182) (lf 14630838358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 125358016593972) (lf 4362477613) (lf 4362477613)) (node (lf 680003) (lf 108861986488346) (lf 680003) (lf 680003)) (lf 3408153)) (node (node (lf 48929945346069) (lf 864791188308672536) (lf 48929945346069) (lf 48929945346069)) (node (lf 105016045559979) (lf 9150620988537844842550) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709958062288) (lf 15570911306) (lf 123709958062288) (lf 123709958062288)) (lf 3391829)) (node (node (lf 123708011454623) (lf 119858982518838) (lf 123708011454623) (lf 123708011454623)) (node (lf 6644359235) (lf 123159933681736) (lf 6644359235) (lf 6644359235)) (node (lf 128108541542600) (lf 999900282413105174) (lf 128108541542600) (lf 128108541542600)) (lf 9328558104))) (node (node (node (lf 1089541) (lf 100061329932299) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 1026915279752052780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082829) (lf 81373255860236) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924184) (lf 127558248497246) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187857) (lf 125359359090788) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 126458870415412) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 108862657576996) (lf 52232641372183) (lf 52232641372183)) (lf 3522857)) (node (node (lf 120409073868947) (lf 119860189790232) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 123159933567034) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 7969759128750899150860) (lf 15772442819) (lf 15772442819)) (lf 3457381)) (node (node (lf 11208532131) (lf 109961632464968) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 125358956970084) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071986469458690218) (lf 6494001601647080685604) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 125351036649483))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 9150638997438796218412) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 87970862596116) (lf 7449747535) (lf 7449747535)) (lf 16510730462)) (node (node (lf 1812127763) (lf 105563585773592) (lf 1812127763) (lf 1812127763)) (node (lf 65424633159703) (lf 8412580088802280210486) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930377) (lf 108863060230186) (lf 136904298930377) (lf 136904298930377)) (lf 3359031)) (node (node (lf 846764701413228692) (lf 136354072559640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953575583) (lf 9150485886046581620800) (lf 12953575583) (lf 12953575583)) (node (lf 9003056068993060733092) (lf 6272631656766815633428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539313)) (node (node (lf 55528894341157) (lf 136354072854648) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 125359358771286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 828759099599880230) (lf 7449927727) (lf 7449927727)) (lf 13691486219))) (node (node (node (lf 86321394720901) (lf 109960223178824) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243495) (lf 112163071459380) (lf 4228243495) (lf 4228243495)) (node (lf 5436416017) (lf 87970996813846) (lf 5436416017) (lf 5436416017)) (lf 3195149)) (node (node (lf 10470203538) (lf 123156845395992) (lf 10470203538) (lf 10470203538)) (node (lf 9076653869361651826838) (lf 1035927976699150390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 192420910907470) (lf 14899675230) (lf 192420910907470) (lf 192420910907470)) (lf 3440961)) (node (node (lf 10805829783) (lf 100066027552820) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 1117015865776078912) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 1044943975133790228) (lf 131407143526599) (lf 131407143526599)) (lf 3416479)) (node (node (lf 127005875364007) (lf 1035922479140732972) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061658452038) (lf 1117021365079048298) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 679987) (lf 1044931881982099498) (lf 679987) (lf 679987)) (lf 119858310512651)))) (node (node (node (node (lf 1335429) (lf 125351036878859) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 918844286689673260) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 16443326538) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 127556101013566) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 126452897726550) (lf 1433745) (lf 1433745)) (node (lf 532529) (lf 14630436916) (lf 532529) (lf 532529)) (node (lf 119860928987282) (lf 96767761055776) (lf 119860928987282) (lf 119860928987282)) (lf 3277083)) (node (node (lf 1261056275853262868) (lf 1053942375476805656) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911211163) (lf 981890284365807674) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709555343520) (lf 15571026008) (lf 123709555343520) (lf 123709555343520)) (lf 3359063)) (node (node (lf 123708011454609) (lf 1053942378832674870) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235326147) (lf 1117012567778066504) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 7969876227838769135638) (lf 61030076604459) (lf 61030076604459)) (lf 102263641554968))) (node (node (node (lf 2483200005) (lf 1053942377423388726) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 1026940573351444524) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 91268860657676) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835801273) (lf 1044946177378304068) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288604689) (lf 128657893703691) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1053967664244621364) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 15570599972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 15034056728) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244527) (lf 1026943872825851962) (lf 35738356244527) (lf 35738356244527)) (node (lf 195719848542276) (lf 1044931879968833548) (lf 195719848542276) (lf 195719848542276)) (lf 3457383)) (node (node (lf 11476983971) (lf 1053952274437324872) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 125359359623268) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906726117) (lf 828755800930730020) (lf 15906726117) (lf 15906726117)) (lf 136348502523928))) (node (node (node (lf 1138699) (lf 105558888153099) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 100061329932340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448523) (lf 96766955749396) (lf 14027448523) (lf 14027448523)) (lf 135255903944894)) (node (node (lf 10403094675) (lf 14631010328) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 981894682143948854) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16644776136) (lf 12349472816) (lf 16644776136) (lf 16644776136)) (lf 3522871)) (node (node (lf 1302559) (lf 1117019159478976536) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1053954475876499520) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 7969741118750436147220) (lf 61029808365639) (lf 61029808365639)) (lf 3473779)) (node (node (lf 94569074278532) (lf 136354475507832) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486189767) (lf 1117018059967332438) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911055) (lf 8781442903887011250214) (lf 16040911055) (lf 16040911055)) (lf 14631010443))) (node (node (node (lf 112711552868493) (lf 119860190306376) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 1035933474257109044) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 96767089967126) (lf 123709085573321) (lf 123709085573321)) (lf 3326221)) (node (node (lf 30238650343447) (lf 100059182432280) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 1026940574022533174) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 118760007204926) (lf 123710025195727) (lf 123710025195727)) (lf 3227973)) (node (node (lf 12819095707) (lf 13691486260) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 119860459274312) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870068535266394310) (lf 828747003898052630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 13691314187)) (node (node (lf 1035927981531652230) (lf 981884785868062764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 1053968771675144294) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007251) (lf 1071984266072408106) (lf 2007251) (lf 2007251)) (lf 1026915279751708683)))) (node (node (node (node (lf 1597575) (lf 128649974415371) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 8412616112101741101100) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314800843) (lf 16443621486) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 999907981276201030) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 125358956118027) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 128649974693940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 729109) (lf 114359947362336) (lf 729109) (lf 729109)) (lf 3244321)) (node (node (lf 10404224882845061103626) (lf 1116994970222805016) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844155546) (lf 981894682412384314) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7181492323) (lf 1044917586317459468) (lf 7181492323) (lf 7181492323)) (lf 3244383)) (node (node (lf 1008911880453079184) (lf 123157785837626) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161633475) (lf 9150611991234194735176) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 1044949472826228758) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 109960223064088))) (node (node (node (lf 13221601413) (lf 900822189384204346) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1026943871886327852) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 107761535320076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007277) (lf 7969930297422576746566) (lf 2007277) (lf 2007277))) (node (node (lf 11879456909) (lf 1053967664244621323) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 1117021358502264884) (lf 169328347856932) (lf 169328347856932)) (node (lf 5973401625) (lf 108862791794726) (lf 5973401625) (lf 5973401625)) (lf 3440941)) (node (node (lf 86322065875085) (lf 125351037157400) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 9150620990736868098106) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195719848296484) (lf 127555697999884) (lf 195719848296484) (lf 195719848296484)) (lf 3457387)) (node (node (lf 15235113123) (lf 125358017052772) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 1117018065604640868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676909) (lf 7010555471708161441828) (lf 15906676909) (lf 15906676909)) (lf 10469408779))) (node (node (node (lf 614411) (lf 1026926277217255488) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 1035927976698888244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198023) (lf 108861583835156) (lf 13893198023) (lf 13893198023)) (lf 3293443)) (node (node (lf 12013723795) (lf 128653330300952) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 9150485880549023481910) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 118759067680816) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 6375612447) (lf 864785696924631084) (lf 6375612447) (lf 6375612447)) (node (lf 7084410014100092207262) (lf 123159933616192) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219142) (lf 1044931880505704468) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 819749693805723692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 126458871365734) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 24696963152) (lf 127555698212902) (lf 24696963152) (lf 24696963152)) (lf 136349911933048))) (node (node (node (lf 112711552966797) (lf 1035937874518523976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 109956934729780) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 108861718052886) (lf 123709085524113) (lf 123709085524113)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 13690634264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644571321) (lf 1026943872557416502) (lf 16644571321) (lf 16644571321)) (node (lf 15101321375) (lf 15570862148) (lf 15101321375) (lf 15101321375)) (lf 3342663)) (node (node (lf 14966841503) (lf 125354795368500) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118368) (lf 1053954476413370440) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266164902) (lf 1044926383081701398) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 10470088728)) (node (node (lf 19864535076) (lf 8633895976193365557292) (lf 19864535076) (lf 19864535076)) (node (lf 128107668906181) (lf 9150639028225121796196) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603)) (lf 100059182432267))))) (node (node (node (node (node (lf 286725) (lf 109960223064116) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1008908582655574060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874766045382) (lf 16443015204) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 2040053) (lf 1044943977012838448) (lf 2040053) (lf 2040053))) (node (node (lf 7527046286980775231620) (lf 125358016593931) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 13690912820) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 15570485270) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3227927)) (node (node (lf 100066162565254) (lf 126450682724376) (lf 100066162565254) (lf 100066162565254)) (node (lf 1414164371814563866) (lf 8634103147273783115830) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025179297) (lf 15570878534) (lf 123710025179297) (lf 123710025179297)) (lf 3260747)) (node (node (lf 10625612834976808763408) (lf 900819991501799478) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 6644342851) (lf 1035937872303800392) (lf 6644342851) (lf 6644342851)) (node (lf 136904835899593) (lf 909828289865531414) (lf 136904835899593) (lf 136904835899593)) (lf 3489857543))) (node (node (node (lf 1597587) (lf 864791188308672523) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 1117004869317623852) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 134704671424600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 206716307161176) (lf 999917876880851032) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 136354072559627) (lf 1695903) (lf 1695903)) (node (lf 105564995944592) (lf 128657491050548) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 96768029491236) (lf 48934106488855) (lf 48934106488855)) (lf 3408169)) (node (node (lf 120407060603027) (lf 1116998268757737496) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 1117004870257147962) (lf 12685107357) (lf 12685107357)) (node (lf 15772475619) (lf 1044925282898968588) (lf 15772475619) (lf 15772475619)) (lf 3375461)) (node (node (lf 3422871587) (lf 123158188490816) (lf 3422871587) (lf 3422871587)) (node (lf 11953940559313576148996) (lf 126457528238166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411962027) (lf 127555698114586) (lf 131407411962027) (lf 131407411962027)) (lf 14630871064))) (node (node (node (lf 1105927) (lf 1026922976333217803) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 8634103141776224976940) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 15570403340) (lf 5436465227) (lf 5436465227)) (lf 16577847487)) (node (node (lf 936845490254913676) (lf 94568469331992) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638307680279) (lf 8633913996089433210934) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 96768432144426) (lf 5973286937) (lf 5973286937)) (lf 3424565)) (node (node (lf 103914654638221) (lf 125358956118040) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 1008916280579260480) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 828744804740546580) (lf 130307497435301) (lf 130307497435301)) (lf 3441009)) (node (node (lf 6778363941) (lf 15034171548) (lf 6778363941) (lf 6778363941)) (node (lf 47834058006599) (lf 126458467762262) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960527) (lf 1044931881579446308) (lf 7449960527) (lf 7449960527)) (lf 102265051504698))) (node (node (node (lf 1155085) (lf 1116998269764829248) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 1035930175722176564) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 15570468884) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 1220629) (lf 900814488306286616) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 119858981945398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489179290) (lf 13557497930) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 6375596055) (lf 1026915283510263852) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 1026943873228505152) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 127555698065428) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 88859811120685952352403462) (lf 94563771777068) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 1117018066544164964) (lf 48933703852103) (lf 48933703852103)) (node (lf 974899) (lf 828759099868315690) (lf 974899) (lf 974899)) (lf 864785695783780396)))) (node (node (node (node (lf 1106053) (lf 14630158347) (lf 1106053) (lf 1106053)) (node (lf 129205167038635) (lf 1008911881190506540) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455107) (lf 2007224) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147479) (lf 891817192172601406) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 14630871126) (lf 1187979) (lf 1187979)) (node (lf 401453) (lf 126457528238132) (lf 401453) (lf 401453)) (node (lf 679955) (lf 118757591285786) (lf 679955) (lf 679955)) (lf 3490073)) (node (node (lf 48930482233367) (lf 100061329932312) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559963) (lf 9150639002936354357302) (lf 105016045559963) (lf 105016045559963)) (node (lf 1013431976446263456) (lf 118761215164496) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473749)) (node (node (lf 106113677893777) (lf 123157517402166) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277955) (lf 1026940575230492744) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093896) (lf 127555698081814) (lf 136355080093896) (lf 136355080093896)) (lf 100059182202887))) (node (node (node (lf 1409392645) (lf 123157517230134) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458380) (lf 1035922479141011500) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886871749) (lf 82472767504396) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905775456473) (lf 130857454469230) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214731789) (lf 126458870685798) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 128657893703732) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 114360215797796) (lf 65427317907479) (lf 65427317907479)) (lf 3162411)) (node (node (lf 6862900449933387776138) (lf 1026930672914726936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 1026940574290968634) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15772442787) (lf 1044928581433901068) (lf 15772442787) (lf 15772442787)) (lf 3539301)) (node (node (lf 11476967587) (lf 119860190478408) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 126458468597862) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071986469458493610) (lf 7305658340891777351716) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 125353654517784))) (node (node (node (lf 1237127) (lf 112163072041024) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 864791188308672564) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 90169885884436) (lf 5302214727) (lf 5302214727)) (lf 16510730430)) (node (node (lf 3422740499) (lf 109961632350232) (lf 3422740499) (lf 3422740499)) (node (lf 11437260579116744491030) (lf 8633941017687197483062) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354476007624) (lf 111062083518506) (lf 136354476007624) (lf 136354476007624)) (lf 3408183)) (node (node (lf 846764701413228684) (lf 125359358771224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015911309487) (lf 119860459208768) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074083391570215076) (lf 6493992585651732906004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359091)) (node (node (lf 55528894275589) (lf 125359359230052) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 128657893703766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943847) (lf 7305703377987562766374) (lf 16040943847) (lf 16040943847)) (lf 10470088790))) (node (node (node (lf 112709673787525) (lf 109956934729739) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 119859652853812) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 90170020102166) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3244301)) (node (node (lf 10000416900) (lf 1026915279751708696) (lf 10000416900) (lf 10000416900)) (node (lf 9076653868811560468630) (lf 1053942375477067830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1576312102153994270) (lf 1900728) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3473729)) (node (node (lf 12819112095) (lf 102265050841140) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 9150620994035402981440) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 1044949472692011028) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477229061658452036) (lf 1035953273654001764) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1666396739890462770) (lf 855785095679164458) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123156846141484)))) (node (node (node (node (lf 1597573) (lf 126452897726516) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 900814489246040108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 16443375696) (lf 129206375243971) (lf 129206375243971)) (node (lf 7986667575) (lf 127556503666756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 126450683002891) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 15033090100) (lf 4362477585) (lf 4362477585)) (node (lf 680005) (lf 12349341728) (lf 680005) (lf 680005)) (lf 3293467)) (node (node (lf 1269787) (lf 1116992771199516696) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1008911882130030650) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 130856380121176) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 864779649745649808) (lf 900822190525055034) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 1026943873765376072) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 1044942875756363798) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102258473893899))) (node (node (node (lf 4630683653) (lf 1053942377691824182) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1035947772606201900) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 93467883945996) (lf 130306155323533) (lf 130306155323533)) (node (lf 1121531563521933528) (lf 1044953873959813188) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5436088337) (lf 128657893974122) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 1117018059967332404) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 96768163708966) (lf 1777753) (lf 1777753)) (lf 3309867)) (node (node (lf 88521223397525) (lf 128656551526424) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244511) (lf 1035951072080609338) (lf 35738356244511) (lf 35738356244511)) (node (lf 195719848542244) (lf 891813890684928012) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 12013854883) (lf 1117002669220626504) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649893058) (lf 126458871251046) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726093) (lf 7969759141945038684196) (lf 15906726093) (lf 15906726093)) (lf 94568470077484))) (node (node (node (lf 106507) (lf 119859653435456) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 119858981683252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448519) (lf 12349243412) (lf 14027448519) (lf 14027448519)) (lf 3162371)) (node (node (lf 12013707411) (lf 15033663512) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 1008916279908171830) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354476007624) (lf 107763951239216) (lf 136354476007624) (lf 136354476007624)) (lf 3359035)) (node (node (lf 2214846491) (lf 1117021358502264856) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 119859653034048) (lf 12819325087) (lf 12819325087)) (node (lf 56631493189671) (lf 6494019607249497178132) (lf 56631493189671) (lf 56631493189671)) (lf 3539315)) (node (node (lf 125355869642914) (lf 1117018062383415396) (lf 125355869642914) (lf 125355869642914)) (node (lf 927851487757353094) (lf 1053968763756265558) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040911023) (lf 891813892429758502) (lf 16040911023) (lf 16040911023)) (lf 125354795655268))) (node (node (node (lf 95118293049477) (lf 119860190339144) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 1053947873035026484) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 12349259798) (lf 123709085556937) (lf 123709085556937)) (lf 3162383)) (node (node (lf 47830836387863) (lf 102258474123288) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 1035947773277290550) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 108864805060676) (lf 15101321435) (lf 15101321435)) (lf 3211591)) (node (node (lf 14966579355) (lf 10469687348) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 123158994157640) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 6125057705276382412822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 9060401163)) (node (node (lf 8486322024707295297670) (lf 1008906383632285740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 1117019166458445926) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007219) (lf 882806693846089776) (lf 2007219) (lf 2007219)) (lf 1035922479140667403)))) (node (node (node (node (lf 1204363) (lf 128652189450292) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 9150485875051465343020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 134702523645972) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023655) (lf 127556637884486) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 125358956437604) (lf 1302663) (lf 1302663)) (node (lf 105564995961004) (lf 136347495612468) (lf 105564995961004) (lf 105564995961004)) (node (lf 565269) (lf 118757993938976) (lf 565269) (lf 565269)) (lf 3277089)) (node (node (lf 87421711769747) (lf 105558888153112) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 1008916280176607290) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15504023779) (lf 6051225687487578062860) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 1335331) (lf 1116994972639232058) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9150620998433449492552) (lf 15235375299) (lf 15235375299)) (node (lf 131407546245323) (lf 6493992588950267789338) (lf 131407546245323) (lf 131407546245323)) (lf 13691314200))) (node (node (node (lf 11074183301) (lf 112162668757003) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 1035951071141085228) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062963875027697804) (lf 108861046964236) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007229) (lf 1044949476047454278) (lf 2007229) (lf 2007229))) (node (node (lf 14026940557) (lf 1117018060974129252) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856916) (lf 837769592020877366) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426882121) (lf 114360350015526) (lf 66526426882121) (lf 66526426882121)) (lf 3457325)) (node (node (lf 103914386186389) (lf 126450683002904) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732412989545260630046) (lf 9150639005135377612858) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425541) (lf 1044943974596919308) (lf 128108474425541) (lf 128108474425541)) (lf 3539307)) (node (node (lf 8338730055520019054755) (lf 126457528680550) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 1117019165116268646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 7231916400593078714404) (lf 15906480301) (lf 15906480301)) (lf 10470121524))) (node (node (node (lf 1155211) (lf 1026926274868150283) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1053942375476805684) (lf 1433647) (lf 1433647)) (node (lf 14966972619) (lf 111060607123476) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 14161207443) (lf 136349911810072) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 112162400550966) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 15570698288) (lf 122610245001371) (lf 122610245001371)) (lf 3522875)) (node (node (lf 2080595991) (lf 900814493943660588) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1026940574693621824) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 882806691967041556) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 125355869642884) (lf 837764092583641132) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 128657894621290) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 24696963120) (lf 1044939578295173158) (lf 24696963120) (lf 24696963120)) (lf 94567060111404))) (node (node (node (lf 6346382602072256233604) (lf 1117002667811340360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 119860189790260) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 111060741341206) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 5771788312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 1035951071812173878) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 111063962566726) (lf 14967070927) (lf 14967070927)) (lf 3457353)) (node (node (lf 1318945) (lf 126454307012660) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 1117004871196672072) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870067985174806694) (lf 8191147084731138834454) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10469179403)) (node (node (lf 19864616996) (lf 7379535393577343860780) (lf 19864616996) (lf 19864616996)) (node (lf 128107668971721) (lf 9150639029324633423974) (lf 128107668971721) (lf 128107668971721)) (node (lf 1859795) (lf 127555698294832) (lf 1859795) (lf 1859795)) (lf 102263641554996))))) (node (node (node (node (node (lf 286739) (lf 13690634251) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 7379562415175108132908) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874766045380) (lf 16443031590) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2007269) (lf 8781541988576371720240) (lf 2007269) (lf 2007269))) (node (node (lf 385041) (lf 126457528238091) (lf 385041) (lf 385041)) (node (lf 4362477615) (lf 14631403572) (lf 4362477615) (lf 4362477615)) (node (lf 1728595) (lf 91269800181786) (lf 1728595) (lf 1728595)) (lf 3277079)) (node (node (lf 819742003734659206) (lf 128649974415384) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1414162721943142426) (lf 9150611981338590085174) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025113761) (lf 130855172161606) (lf 123710025113761) (lf 123710025113761)) (lf 3178833)) (node (node (lf 106113677910173) (lf 112162401124406) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 1053952271081717832) (lf 5033746499) (lf 5033746499)) (node (lf 1117020816129425608) (lf 936849887629803542) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060122648))) (node (node (node (lf 1597603) (lf 900819990092513334) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 119858310856748) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 16443572408) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924214) (lf 127557845844056) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 136354072715384) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 136354072559668) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 12349374500) (lf 52232641470487) (lf 52232641470487)) (lf 3424553)) (node (node (lf 120409073885339) (lf 112163608395800) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 119859250380858) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 828755799320117260) (lf 15504007363) (lf 15504007363)) (lf 3391845)) (node (node (lf 6644097059) (lf 1116998271174115392) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342723) (lf 128656551526486) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407411765419) (lf 1044953871141240858) (lf 131407411765419) (lf 131407411765419)) (lf 15033491480))) (node (node (node (lf 188423) (lf 1035930175722176523) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 9150611975841031946284) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 82473304375316) (lf 5436465223) (lf 5436465223)) (lf 16577716415)) (node (node (lf 1543675923) (lf 10469408792) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 981890284097372214) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 12349423658) (lf 8120901657) (lf 8120901657)) (lf 3473717)) (node (node (lf 103914386137229) (lf 126458467762200) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 8412616123096857378880) (lf 12953575607) (lf 12953575607)) (node (lf 9003074085041039229124) (lf 7969669061156398088212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457393)) (node (node (lf 6778429477) (lf 125358956576868) (lf 6778429477) (lf 6778429477)) (node (lf 56630687899719) (lf 128657491050582) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960495) (lf 127555698196516) (lf 7449960495) (lf 7449960495)) (lf 105563585773579))) (node (node (node (lf 9887652990688889487364) (lf 112163608395787) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228243499) (lf 1053944574500094004) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 130851816718356) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 3556974613) (lf 94563771711512) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925142) (lf 123157516828726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410617757850) (lf 13960151120) (lf 120410617757850) (lf 120410617757850)) (lf 3375425)) (node (node (lf 6375858207) (lf 1035922482765021228) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 1035951072483262528) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 1071957876316946452) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 100617059360931) (lf 119858310578220) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852101) (lf 1053968771272491110) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 7453277332776530870314) (lf 811091) (lf 811091)) (lf 112161729118219)))) (node (node (node (node (lf 1138821) (lf 14630871092) (lf 1138821) (lf 1138821)) (node (lf 129204361715875) (lf 8412580083304722071596) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410416455883) (lf 16443277380) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 972881985465417790) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 15033491542) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 128656551526452) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 90170691190816) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 48930482233365) (lf 119858981683224) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276715) (lf 7379562422871689527354) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709958062240) (lf 15570960464) (lf 123709958062240) (lf 123709958062240)) (lf 3490133)) (node (node (lf 123705863938193) (lf 1026920781068402742) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624713411) (lf 1035947774485250120) (lf 13624713411) (lf 13624713411)) (node (lf 136355080077512) (lf 1071957876451164182) (lf 136355080077512) (lf 136355080077512)) (lf 100064618266648))) (node (node (node (lf 2483134469) (lf 1026920779659116598) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 1116987273641639980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 112713566560397) (lf 84671790792716) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456441) (lf 1044953873557159998) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288473613) (lf 126458870415371) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 136354475212852) (lf 12550856883) (lf 12550856883)) (node (lf 65426780905495) (lf 118758262374436) (lf 65426780905495) (lf 65426780905495)) (lf 3195179)) (node (node (lf 8043492070650799079562) (lf 1053952271081603096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 1035947773545726010) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 828759097855049740) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079)) (node (node (lf 12013838499) (lf 123158725361736) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342661) (lf 128657491853418) (lf 112713432342661) (lf 112713432342661)) (node (lf 1062978719843958954) (lf 7969741127546529169444) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 126452897726488))) (node (node (node (lf 1368199) (lf 112163071459339) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 900819985864507444) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 91269397528596) (lf 7449731147) (lf 7449731147)) (lf 16510599358)) (node (node (lf 5570224147) (lf 13691486232) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 918844287360761910) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15034163400) (lf 118758665027626) (lf 15034163400) (lf 15034163400)) (lf 3424567)) (node (node (lf 846763051944411276) (lf 136354475212824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015911309471) (lf 123158994092096) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041038983332) (lf 7305649324896429572116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391859)) (node (node (lf 125905692565667) (lf 126458870857830) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 136354475212886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943823) (lf 7969786164642314584102) (lf 16040943823) (lf 16040943823)) (lf 10470121558))) (node (node (node (lf 95118293082253) (lf 109960491614280) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 123158187737140) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 91269531746326) (lf 114912858317001) (lf 114912858317001)) (lf 3260685)) (node (node (lf 85771907383428) (lf 1053936877918584856) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 1116992771199778870) (lf 136902151184567) (lf 136902151184567)) (node (lf 192420910841886) (lf 15973417070) (lf 192420910841886) (lf 192420910841886)) (lf 3522881)) (node (node (lf 14966595743) (lf 105563585773620) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 9150639008433912496192) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 1044953870738587668) (lf 135805726941383) (lf 135805726941383)) (lf 9059893259)) (node (node (lf 1035923583015338118) (lf 7084369473998944649260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1053967672163516516) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023669) (lf 127555698245674) (lf 2023669) (lf 2023669)) (lf 123156846174252)))) (node (node (node (node (lf 1204359) (lf 128649974415367) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 981894681472860204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 16443441240) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040055) (lf 936857586492899398) (lf 2040055) (lf 2040055))) (node (node (lf 1302667) (lf 136348502523990) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 125351037157428) (lf 106114751783085) (lf 106114751783085)) (node (lf 679957) (lf 107762877497376) (lf 679957) (lf 679957)) (lf 3178785)) (node (node (lf 10404224882845061103626) (lf 102260353220632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844221098) (lf 918844287629197370) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913040483) (lf 15571075166) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 1008894837821505680) (lf 112162669559866) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 1053965471529648200) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 7969903249436533407766) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 105562176487448))) (node (node (node (lf 10000375941) (lf 864793392096739386) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 1053962171115716652) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 96766418878476) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521933496) (lf 1044957172494745668) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5436219409) (lf 136354475335800) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1053968763756265524) (lf 12550824083) (lf 12550824083)) (node (lf 5973401673) (lf 12349390886) (lf 5973401673) (lf 5973401673)) (lf 3375405)) (node (node (lf 88521223397517) (lf 14630436888) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 1053965470590124090) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 936849886958714892) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391851)) (node (node (lf 15235080355) (lf 14631403676) (lf 15235080355) (lf 15235080355)) (node (lf 918844288368394372) (lf 128657894506602) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726061) (lf 1044928583044513828) (lf 15906726061) (lf 15906726061)) (lf 94568469331979))) (node (node (node (lf 221195) (lf 119859652853771) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 123157516566580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 104463537258516) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 14161191059) (lf 125354795368472) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 8412616117599299239990) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354476007624) (lf 108863462883376) (lf 136354476007624) (lf 136354476007624)) (lf 3391803)) (node (node (lf 2214846487) (lf 94568469397548) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 123158187917376) (lf 12819292335) (lf 12819292335)) (node (lf 61029808136231) (lf 828755799856988180) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 1026915284114751620) (lf 1117019161895043174) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 1117019159478976598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1076488969238724782) (lf 972878685722574886) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 125354795368459))) (node (node (node (lf 112710479093893) (lf 123158725189704) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 1116998268757737524) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 104463671476246) (lf 114912724066449) (lf 114912724066449)) (lf 3211535)) (node (node (lf 47832447000599) (lf 105557411659800) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513974) (lf 1053962171786805302) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195679) (lf 114362363281476) (lf 123710025195679) (lf 123710025195679)) (lf 3227975)) (node (node (lf 12819095703) (lf 14631010356) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1026932878649098312) (lf 106115288670369) (lf 106115288670369)) (node (lf 8781695141208057757862) (lf 6493992586751244533782) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 126452897726475)) (node (node (lf 3288653861) (lf 8412535047308448284716) (lf 3288653861) (lf 3288653861)) (node (lf 119311039013061) (lf 1117021365481701482) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023651) (lf 891813893100847152) (lf 2023651) (lf 2023651)) (lf 1053936877918584843)))) (node (node (node (node (lf 1335435) (lf 136348502523956) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 112161729462316) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 1103489671851704356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023607) (lf 972891881070067792) (lf 2023607) (lf 2023607))) (node (node (lf 1433735) (lf 126458467762187) (lf 1433735) (lf 1433735)) (node (lf 97318457409680) (lf 15034171444) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257321074708) (lf 15570567200) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3227943)) (node (node (lf 102815008792731) (lf 119859652853784) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8412616119798322495546) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772459235) (lf 6125012663782550487052) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 2617548835) (lf 900825489059938368) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9150639012831959007304) (lf 1613893) (lf 1613893)) (node (lf 131407546245291) (lf 6494019610548032061466) (lf 131407546245291) (lf 131407546245291)) (lf 13690404875))) (node (node (node (lf 13221666949) (lf 119859250151435) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 1053965469650599980) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 111060070252556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941693) (lf 1044953874094030918) (lf 1941693) (lf 1941693))) (node (node (lf 11879587985) (lf 1053968763756265483) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 981886985562439734) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 118758396592166) (lf 48934106505241) (lf 48934106505241)) (lf 3522861)) (node (node (lf 103914386186381) (lf 128649974693912) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405495) (lf 918844288031850560) (lf 106115691405495) (lf 106115691405495)) (node (lf 130307766132933) (lf 1044953870201716748) (lf 130307766132933) (lf 130307766132933)) (lf 3285391)) (node (node (lf 1351717) (lf 14631010390) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 1117021364139524202) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1067481769849749676) (lf 7305703376888051138596) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 100066028216374))) (node (node (node (lf 1269899) (lf 1035933476472012864) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1116992771199516724) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 114359142055956) (lf 16040714443) (lf 16040714443)) (lf 3449251)) (node (node (lf 12013756563) (lf 94561490010136) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 119860459126838) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 12752191550) (lf 120410684874907) (lf 120410684874907)) (lf 3244351)) (node (node (lf 4228112411) (lf 112161730035756) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1035947773948379200) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 891813891221798932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251)) (node (node (lf 1368103) (lf 864785690750517292) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 136354476015736) (lf 1646665) (lf 1646665)) (node (lf 202317522141232) (lf 1044943976341749798) (lf 202317522141232) (lf 202317522141232)) (lf 94561490010123))) (node (node (node (lf 7526974222789667537028) (lf 1117002668079775816) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 123158724673588) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 114359276273686) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326223)) (node (node (lf 819742003734659206) (lf 14630158360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 1053965470321688630) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 114362497499206) (lf 14967070879) (lf 14967070879)) (lf 3490121)) (node (node (lf 35736342700049) (lf 128653330300980) (lf 35736342700049) (lf 35736342700049)) (node (lf 869299194036617376) (lf 119860189904968) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835916005) (lf 855785094336987158) (lf 136904835916005) (lf 136904835916005)) (lf 10470121496)) (node (node (lf 1400875) (lf 918836590108164140) (lf 1400875) (lf 1400875)) (node (lf 972891882211819716) (lf 16442818572) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1859763) (lf 7305766433879904206896) (lf 1859763) (lf 1859763)) (lf 102258474123275))))) (node (node (node (node (node (lf 548883) (lf 9060401204) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 918839888643096620) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 16443064362) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 1044953872617635888) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 128656551526411) (lf 647215) (lf 647215)) (node (lf 4362477615) (lf 15034056756) (lf 4362477615) (lf 4362477615)) (node (lf 712787) (lf 96767358402586) (lf 712787) (lf 712787)) (lf 3326231)) (node (node (lf 18143619768341) (lf 136347495333912) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834533905444192282) (lf 8634112154473037873206) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622460577) (lf 118760812511306) (lf 123709622460577) (lf 123709622460577)) (lf 3342673)) (node (node (lf 123705863954589) (lf 100066027814966) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570617411) (lf 1117002666804428872) (lf 5570617411) (lf 5570617411)) (node (lf 136355080093924) (lf 972878684648833046) (lf 136355080093924) (lf 136355080093924)) (lf 3489857547))) (node (node (node (lf 7158066364012550996100) (lf 100064618528822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510458404) (lf 123156845740076) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323595) (lf 134705745428568) (lf 130306155323595) (lf 130306155323595)) (node (lf 206716307161176) (lf 1071975470918910040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 125359359058020) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 125359358771252) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 107763145932836) (lf 47834326425623) (lf 47834326425623)) (lf 3457321)) (node (node (lf 120409073901723) (lf 109956934729752) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559197) (lf 123157785264186) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (lf 3424613)) (node (node (lf 6644129827) (lf 112163609083976) (lf 6644129827) (lf 6644129827)) (node (lf 125907571876035) (lf 15034171596) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071986469458690250) (lf 127555698163744) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 125353386082328))) (node (node (node (lf 319495) (lf 1053944574500093963) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 9150620983040286703660) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 84672327663636) (lf 6376005711) (lf 6376005711)) (lf 16040845503)) (node (node (lf 1812111379) (lf 100066027552792) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1008911881861595190) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 107763548586026) (lf 66526426767385) (lf 66526426767385)) (lf 3522869)) (node (node (lf 720662262378037388) (lf 128657491050520) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575599) (lf 8486403099391829803072) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 1044917586854330388) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023)) (node (node (lf 29140078338053) (lf 126458468204646) (lf 29140078338053) (lf 29140078338053)) (node (lf 56630687883331) (lf 136354072559702) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449927759) (lf 1044953871812329508) (lf 7449927759) (lf 7449927759)) (lf 109961632866376))) (node (node (node (lf 1206973497100812292) (lf 109956934729735) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449468971) (lf 900825483422728244) (lf 7449468971) (lf 7449468971)) (node (lf 5436465225) (lf 84672461881366) (lf 5436465225) (lf 5436465225)) (lf 3178765)) (node (node (lf 85771907383428) (lf 119858310512664) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 14497022040) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 10805829787) (lf 1116987276057837612) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 1053965470992777280) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608413863) (lf 1044942875622146068) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)) (node (node (lf 127005875298467) (lf 123156845461548) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477229061188665412) (lf 1117019166055792742) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 811059) (lf 7969786166841337839658) (lf 811059) (lf 811059)) (lf 94567060389932)))) (node (node (node (node (lf 1204357) (lf 15033491508) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 9150449846254446313516) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 16443293766) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986798679) (lf 999903583229689918) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 125353386082390) (lf 1302673) (lf 1302673)) (node (lf 4362477585) (lf 136353133035572) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 91270202834976) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 10330573015638421454868) (lf 123157516566552) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015911276699) (lf 918839889582620730) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709957996704) (lf 122060286967896) (lf 123709957996704) (lf 123709957996704)) (lf 3539285)) (node (node (lf 123708011454621) (lf 1035927980323160118) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161584323) (lf 1053962172994764872) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 7305766419586253045782) (lf 1925227) (lf 1925227)) (lf 100059182202891))) (node (node (node (lf 4630618117) (lf 1035927976698888203) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510409228) (lf 123159933452332) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323589) (lf 90169349013516) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905775325369) (lf 1044943978355015748) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 128657893941354) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1035953265466703924) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 122056797306916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 1117002666804314136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 1117012566838542394) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876069) (lf 7969786150348663422988) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 15235063971) (lf 1026930676673052744) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 136354073247864) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071985919098699946) (lf 6494019616045590200356) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 128649974185995))) (node (node (node (lf 1630343) (lf 105562176667712) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 112162400288820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 93468420816916) (lf 6375989319) (lf 6375989319)) (lf 15973728446)) (node (node (lf 10134659219) (lf 10469687320) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 900819986804178998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644833497) (lf 15570649130) (lf 16644833497) (lf 16644833497)) (lf 3506487)) (node (node (lf 846764701413179532) (lf 1035953265466703896) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325111) (lf 1035940077366984768) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 7969732111551181389844) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 125905692565637) (lf 128657894113386) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520195) (lf 1035953265466703958) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040943791) (lf 1044931881713664038) (lf 16040943791) (lf 16040943791)) (lf 14631010315))) (node (node (node (lf 112710479126669) (lf 119860189790215) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702699) (lf 1026926274868150324) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 93468555034646) (lf 123709085573325) (lf 123709085573325)) (lf 3293453)) (node (node (lf 10470203524) (lf 1116987273641295896) (lf 10470203524) (lf 10470203524)) (node (lf 12886417590) (lf 123159933534262) (lf 12886417590) (lf 12886417590)) (node (lf 1576312102153994270) (lf 108864402407486) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3547567)) (node (node (lf 10671579287) (lf 109961632350260) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 112163608510536) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 1044957169273520148) (lf 135805726941351) (lf 135805726941351)) (lf 94567060045835)) (node (node (lf 1035927981061849222) (lf 819749695953223724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502125765) (lf 1117018066946818148) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007267) (lf 1044953872214982698) (lf 2007267) (lf 2007267)) (lf 1026915282100977708)))) (node (node (node (node (lf 1335431) (lf 128651921014836) (lf 1335431) (lf 1335431)) (node (lf 8633913991695816810634) (lf 1008916279237083180) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416439491) (lf 2007272) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712130791) (lf 972886383511928902) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 136347495612427) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 126450683002932) (lf 106114751766673) (lf 106114751766673)) (node (lf 729157) (lf 108862389141536) (lf 729157) (lf 729157)) (lf 3211553)) (node (node (lf 1270031589404983306) (lf 119859250151448) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 855787295844221082) (lf 900822185827434554) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 828744804203675660) (lf 7181475939) (lf 7181475939)) (lf 3162463)) (node (node (lf 8265006124671624773776) (lf 119859250954298) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235342531) (lf 1117015866312949832) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 1044946174291296278) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 105557411430411))) (node (node (node (lf 11074117765) (lf 864793387331960843) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 1117012565899018284) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963875027697860) (lf 12349177868) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1121531563521802424) (lf 1044946177512521798) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715085) (lf 1035953265466703883) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 1117019159478976564) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120901719) (lf 107763280150566) (lf 8120901719) (lf 8120901719)) (lf 3391789)) (node (node (lf 103914654638235) (lf 15033090072) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356211743) (lf 1117015865373425722) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603336999258325028) (lf 999900281742016524) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 12013887651) (lf 15034056860) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 136354475901048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 828759099465662500) (lf 15906676941) (lf 15906676941)) (lf 10470088756))) (node (node (node (lf 352267) (lf 123158188318784) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 1026920777309929524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 107762072190996) (lf 16040730831) (lf 16040730831)) (lf 3227907)) (node (node (lf 10403111059) (lf 126454307012632) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 8633977046484216512566) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 114361021104176) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 4228128799) (lf 819749700650844204) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 1116998268757917760) (lf 12819292319) (lf 12819292319)) (node (lf 65427854647335) (lf 828759098391920660) (lf 65427854647335) (lf 65427854647335)) (lf 3375481)) (node (node (lf 125355399856260) (lf 1117021360918298730) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 125359359737956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449747505) (lf 999900283486847014) (lf 7449747505) (lf 7449747505)) (lf 128653330300939))) (node (node (node (lf 112711552835717) (lf 123158725222472) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 112163608395828) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 107762206408726) (lf 123709085556881) (lf 123709085556881)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 109955995041816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 1117012566570106934) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 118760409858116) (lf 15101321423) (lf 15101321423)) (lf 3260743)) (node (node (lf 14966579351) (lf 15033663540) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 1035940077903855688) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076843046387410583718) (lf 6494001593950499291158) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 10469179399)) (node (node (lf 162730942447652) (lf 8486322023603420708908) (lf 162730942447652) (lf 162730942447652)) (node (lf 128107132035269) (lf 9150621013826612281444) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023635) (lf 936849889374634032) (lf 2023635) (lf 2023635)) (lf 100064618266676)))) (node (node (node (node (lf 1597579) (lf 136347495333899) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 119860459044908) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 134705745002532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781943) (lf 999913478834339920) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 126458468065382) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 125358956118068) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 91270471270436) (lf 52232775721031) (lf 52232775721031)) (lf 3309863)) (node (node (lf 120407194837147) (lf 1026926274868150296) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 9150485882748046737466) (lf 12953559227) (lf 12953559227)) (node (lf 15369789635) (lf 6493947545257412608012) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 2885984291) (lf 112163072213056) (lf 2885984291) (lf 2885984291)) (node (lf 6778560579) (lf 14631403606) (lf 6778560579) (lf 6778560579)) (node (lf 130307900137643) (lf 1044928582373425178) (lf 130307900137643) (lf 130307900137643)) (lf 9060401176))) (node (node (node (lf 13221798021) (lf 119859250815034) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 1117015864433901612) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 114358605185036) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16376496316) (lf 1044957172897398858) (lf 16376496316) (lf 16376496316))) (node (node (lf 14027071633) (lf 1117019159478976523) (lf 14027071633) (lf 14027071633)) (node (lf 169328347742228) (lf 1008908583326662710) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882073) (lf 122056931524646) (lf 66526426882073) (lf 66526426882073)) (lf 3375413)) (node (node (lf 88521223348365) (lf 136347495612440) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 900825484362317888) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307766132901) (lf 1044957168736649228) (lf 130307766132901) (lf 130307766132901)) (lf 3375473)) (node (node (lf 55528894275619) (lf 125354795368534) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 15034171478) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7453277329477995986980) (lf 1957999) (lf 1957999)) (lf 100066028249142))) (node (node (node (lf 1400971) (lf 1035933474257109003) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 900822184887795764) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 118757188632596) (lf 14966972615) (lf 14966972615)) (lf 3482023)) (node (node (lf 14161240211) (lf 819749693805658136) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 123158994010166) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244874) (lf 13154844740) (lf 122060489244874) (lf 122060489244874)) (lf 3277119)) (node (node (lf 6375596059) (lf 119858311430188) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 1053962172457893952) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777123) (lf 936849887495585812) (lf 131407277777123) (lf 131407277777123)) (lf 3473785)) (node (node (lf 3691372583) (lf 900814488306352172) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 1035953273251348580) (lf 44535120453701) (lf 44535120453701)) (node (lf 24696717360) (lf 1044953871946547238) (lf 24696717360) (lf 24696717360)) (lf 819749693805658123))) (node (node (node (lf 7527046280383705464964) (lf 13691314262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1026930672914726964) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 118757322850326) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162391)) (node (node (lf 86871553228934) (lf 15032811544) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814629418) (lf 1117015865104990262) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 118760544075846) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162443)) (node (node (lf 1297054836638023696) (lf 136349911810100) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 869298094524989600) (lf 123158724788296) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108608659657) (lf 882806692101259286) (lf 128108608659657) (lf 128108608659657)) (lf 94567060045848)) (node (node (lf 58827831877675) (lf 837764094462738476) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044949476249747652) (lf 16442884116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1728691) (lf 7969885249331675054128) (lf 1728691) (lf 1728691)) (lf 105562176487476))))))
set_option maxRecDepth 524288 in
private def p29615 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc36346bd8dde1af2354c6ef0d511c5639087148dfb1c8437e47338e8e1ce2398c7470e611bee3a386fa8e531d1c39446578ed6195a396c76b0e651c7e3b5872c8dc71b8c38f47078dc61c1a34dc73d0d3519563b386548bd71d4c2f5474b8ea217aa32bc74b0bd5002632b80088cab195400446538ca6002208ac1530229159e22985669ddf01347774e9980be3a62749c05f1d250a4e02f8292846f017c11b4e73817e39ca20ec0610839020e02d808280ff016c03f45478c0a151a0f5c04d03d5107e030841e83e701340f941ef809a07ba0f6c04d03d907c602681f08437017c10d421380be084a10ac05f0429085e02f82169cc3017c730421980be0862319c6030c650f5602783d4820b012c082407d80b601f203dc05b00f5020602d808081ff012c07f45458c0a15122a6c6050a99152630285488a9718142a546358c0618d231bc6030c6d394602e8e50825b0174096412b80ba04aa1ebc04f07ad0f6602783d89d030e4c7404e47809a391a7a6c5b70c7d045602a80c702293d2e29480269e9310c423e4f478d8a1aee3a386ba9e8b18fc2db81d49e8716ec19282509e8305a40814f3f8b76094279ec3251cb13cee2dd84369e0704fc01a80ee8e3b05b4281819487b7013c1ed46919e061a42370c0bf08f91b7638e86e08d3b1a743aa86dc9e73014c0568225005a019279bc0c5020e03da79ac25701720a82775c05d02e63cca731c1c51cbd1c6e02f8e62811313b40448eeb0e3519e633c80888d1f011c3474f33818211540534f2380123c8c3354f3184ea0a82797c0bb029d159e02683f30ace0f62796c05f04de029a210c06108413b460448ed101f13cae05c8f2a884701842114f2b809a09c40534f2782ba01547934f298126029414e4f2781920b1c76f4f2581260a8276bced700c919f633e80889e471d5432b4f21811e028414e46738ce602223a6c7690e9a17aa78fc38b07693c7601d80e68dbf1cf436f4f1b81420a82785c21d05311a3e064815b00ae0bf416381151e161a0c34746b38e3a1aca080c04b02013c66025817701fd1bc63aa86f081fb06ac12a40cf819e03f278bc04b02d203fa37cc6e30df13c561b482a09e273adc7714ed79dae0222788c03704723c3e0d581d08ceb19d40444ec985fa022476481149e1b3bcc1b14ecf83523b3a785c0c901ed080617e82009d8b01347624f0980ae0802360c7690d813c1e068814e9e0b0a241b146d58ed21b52781c73d0d613c0604782a09dff0aa475c4efd8c620be277dc0bd05413be638386e30ce13bde01d80ea8cdf1acc38e866e9deb02e412182989de71d6c3744ef192fa039446c46598d66002438e86589ddf09c40f54eed8d8a1a9e3a386a69dd71cf433c470d8096033c08046618cc21c32762c2711d891b961f9847c8da71b4c3b586e51dd30a441ae475b8eba1d6a33dc67b01111c263b487089dcf0aa415d4eaf86ba3abc3694ee5831e0dea771c2a90571199615486649d8f115c05340fd809605d407e46ad8406022476386ac8d571d943554ee18eaa1a72081c04b02053b7e02280891da203ea76ec76b0da53b6e15c8eb70c491b0636082b88cd31d9c33447358bd61cd43914ed9831e0dfa76bc6730eca199a33bc67701111bd63aa86f49dab0184769c451014d1a1634280888d071d543414ed18d061d5433b46858cf21a1407b467f8eca19fa767c27d009a0b640f54ecd8e7a1a42765c36b03251a363b3868c9d931a34763c7670ce91c0e348873d0e0539fe34a817e825f017409747358ed61d2a0edc05f03b51a7e0308e7e8cb7196c34f42db8ed21cd207ec2db01f9076e13c821683a7074c00881da9d8b06a40f54745809a09f40d481ec8cbf197c3a24ec3809e0e2c1eb4ec1802600940e84ebf88ca10da098c05d02611b4622f85088cc7198c368466586021b4c33287570c493af60d981b50c013a5e1938e968cc319843b04ebb80de10fa751cea30da53ae615d8eb78eb23ad63b486c08cbb1d6c32e86e906b93ace141835c9d63186430182ed0c6d3abe33286e49d5b1b94364c76b0d913aae07a82ce9d530a9c0f082cc8e9f1d3c2f54ea78c2a192a345c6610d153a9625e8c7e9d471dac3ab4ea1831e1442388c76b0e213a7e18b831905660852361c75d0d853a7601080230a593a6e037818d02953a660dc827b04293a5e0c5806f02953a562f78e64852709e4109417d852605f41b14e9384ee0852241c5b3082a10da23dc47b0126120a748c00f00460ed2747c3170636017c0d58279042908de0d5823704253a361a183169cdb0e4c7364e8b81ce00840eb4e8986420c6a743c08f012613fa742c3250c7d3a0e1f18d0287a7013c1e946f78dee1a1639e8684835f026404f8026835b06b40d786009d03013c22c83d29cff116c2114e7d809e18cc30b83da9cf718c426a4e7982da13fa73bc02301d91c5e3b287169ceb180c30a86369ce7141422a84809ce302f41ba82a09cdf185430d85849cdb018422c841c9cd716ec2f88e69865218fa733c5f11ccb0c9c31f4e6384f6085a730c1b10425397e31285331cbb1d64392c7690e49396e2f88e598b7618fa72bc0d501be052272ac47108f2029a729c60b097e189a728c0df0259393e30686269c9b189c2f182b89c970a342ef4e4985560cbc17f4e47836209dc0f94e45851a089a721c1e103ed) (ReplayFast.packedGroup 6 0x1d6c31250658a2e14ca3e6c06100ba13cc27147c3831e052a3bec77d064e1efe02d801b001a01743ddc0eb02991df63be87c30f7d1df63be80e50f751f0e030805d0f861df43dd87d105560aec27284e30d7e12143e684e70e22184c07a84b9095d3aae3098eaaa0c7016c00d800d00ba03ac0a3455f8abe1802830c32500b6003402f801d1d0a417e7e282568e6707fc18285950e661b6282ec00d003a075a331c2cf0cc618922eec65f0bb9416e30682cf0c4e198e3318762a0b3120421d5057812e022c14e505584ee06c40f6505384e2413a828c03900fd06de0db81b90c01413e0d481eca09b3ff4194807c88ff030423f4653808e06743294f9787163e5a825c3750531412605e904782d6029a822c42b0c7d410e05e904182da029a81fc46107b140f6137829ca07706ac1094dfd82d609cc1b683588ceb0dd41b58dfc878f03240ad80450cea19dc76f86551dc20f1c0f14e4d86be1b9c3748eb50eb6393281cc539206f397431250358a2e14da819c03f1eed40c681380a700ba0c6a817cfe10b2940b62ed902b8cbe1d7a581c5150a322c0a31bc5af0b661072169c2ef0c6d0b2e16585e305a519be11080650cde3c22814c27306b1409e02f8279014d40962d985a8a04709f40f5502188663ff280fc0dd02614076373835e9da3011476845258a4a406e30f8600a0330a5c19285bb00e2095280bc25d033e087c101501582de035c082500388b2400a809c171062209e41ac42a3849202e403f429b8546024414d50118d861ba2807c33d055a0c52806c079029d3e061bf8f810a21402e28a8532a0131c7c39150078a2a195a077c0d1025503a6077800f01d1401613d8236a0070e4c1ea50018a623ffe37f8736877b0af42f3853687670ecc00983bc9ffb02ec03f4ffb871a0ed27fcc079024a05327fbc5fb0a8e151401f838f07693fd639686b49fe71b5c3618ee69fe3082c7444fef80e210ea7f4c51d0b4d3f6e0c78378917f105426f48bd824a1382456c521004d22761d5843e8eeb18147a646db8a42147c0134303915a22742798303115a2274279877500a21b6a45bc5f709bd224e145822a910b016402b859690bf0c8431f48459de60d7a417c18d030e029a36dc6db11091fce146822a8db710542718fdb09bd0c0e4428893060617dc26f889c860722f4456805500b2015c3268649065a16fc14085970baa1cdc39d84570eb61bb436d850f0a123fa4181817b0966217c4228361069e0a3441787f31c9e16ec1908f5d117d224e45e88930c9a192422e82810ba9224e44285f70bda181c30a8893117e12dc44e862709c21d6436a82db116d3f6e2fb864d02e2192414085f10b66173431f80a7061611dc7d7818d0a1d22de02c80570b2e16647f185bf0bce22dc32785b70c7e3f6c18588449fdb0cb41af4feb841616a27f4c05500ae0cb4181834310893f9e10583149fcb0aa41824fe380b2015c7ec4fe18eb61cda7efc645062d3f7618286d70eb6189a7edc05500ae0c127ecc5170b313f5e22e85d49fab016c05b80a69fa7003c0e84fd19d2e0c9c0538fcf80b6052a7e6c38b07de0f4a3a5c55b0e621d2a7e5c03900f93f262108423071a10fa7e3c03b03ad1bce33486f28cff00ac02280ab00ca1ce433f86669f8b18140eb4fc38a46169a7e0c2751f7f115c2ea4fbd80ba13dc27980a7002a04b27ddc16f01ae04aa7dcc5bb08793ede26c8e509f6b09cc14e4f7980ca3de40bf40f782c20b1c07b4fb381a2059c099812a9f6302bc01780649ee316c47b84faf825604bc06f84de9f5b0a747d5c0a508f93ea601a80ea9f4f05d407f4f4b81820a722b6c52b1e9515a62b4856d0c013e96139829e9f4718743244f1b9e36064a1cbc397072a1802764c05704ca3b227d0c27306d23e627cfc39107690dce1b9863e9f3b050c31f4f9b88a60f527ccc0c105413e5e1f883d49f2b0dbc31f4f938b6616b2756cead06b93e462e686489f1f14742a24f8d84ea0a627c5c27505393e2605081929f0f0db41398efa9f0b05e41ac4f838682029a7c0c27302f23cca7bfc5230b593df61c083c89ef705fc0338f798cd21a5a7bbc39107713dd622f83da9ee7117c1ec4f718a3a16b27b7c45f07a53db615482fe9ed70b041ac4f69877216dc21d4f67890e3cda7b2c45307a53d8e15c8eb50dce0d72126c24d049618fa7b0c38b07a53d7e31884d09ebb180c31f4f5b895203ea7acc6731cfd3d5e36d85ea9eab05e427f4f279e4e0d627a9c38b07b53d4600b81d09e9f11841c583d49e6f195c35f4f2785021922129c3810795093e129863d049d3a2e01b80b70496050c03d4e7d8b6618fa73bc54107711dae0ba81028ed300840764767817610c403f47658b6a09521c8c391071e18023aec037049a10d403f475582be19ca174c6310b150b8617085f905d11d4e0098e768ea3014c76b46658c1a1992100c05704011d3e1348f268e8f180c73e473d80763a2a39cc1551e6d1c9e01d81d08407015c101411780aa045a08cc05502310f2e02483ca80cb014c03243c980920f221e6c0490799078e02381e281f7011407d40f9808a03e207bc04501ed102602c840880cf014c03347218eba1d3a366c75d0d991a963ae86a48dff1d7439346b78ed21ada004c755001119ce3b286728ca71d9432946ef8eca1bfa376c6ef0dd91b6e37786da8d8f)) (q (ReplayFast.packedGroup 6 0x1fdc88b91390c6218ac87083dd013a0234026801900160f7c65a8cdf0772150415090e68c571fdc88b9139227a18ac43a8631013a023402685810f2a0a8487582911b9118ae89e87f7227218ac318804d00960b9c15288750b0616043c287a7224a1eb289ec7f7227218c488b809b011a00540058199227703ac88251398096320c04d9117011a066464e87a5002a002c08380eb18c544de0258c82a26b013c1e28d02a1f30c8c87c511790261e9286dc04f18b20f7c62b4813a22e1fdc409863121b5445e40991350fee445c26651358fee204c318804d1969204e88587f7223218bc409512f8b723a12409c04b1906204c0268cc09027005400580eb002e204c87281d718c632c408381f5193a0dd466d4813802a002c075881301ca318a88cc6150c69442e30c82ed0c6921e60278d02905b0bbc73a47f7a25e446404e808d009a002c00b8cbd1cea185431987f710ea160c150910a8fef3ac40268cbd009631fc005801710f2075c65681f519b20da467882c70fee0714416512fa23211fc027804d0032002c1ee86150c6644d47588cff197a0f7c67b912f077144d6046809d10ae0a84899c29119b144ae2c08402a23344ac23f8465009e446488a84030c5a39d288cceb10c66445488b9118a25711fc232804f0016005c88a880f080644cc2c181d7225544ce232804f0806160c453512b838a023404e82a11946013c0258c6b225632a27b1c2a71ec544c61488362a25f15f4887512d8ffe071442c512b89464432894c04f009a32e2893c04d197544960e2911e90f315f42c1887890271fdc0f08812a24707d466c511fa016444e83782b888ff11fc3d2510b99b2075c6acc1f5195911fe04d847f011a06646ac804b002a002c885911f2226042c08680eb1889444e30a8c99222618ca88fcd0b22263442885c47f1ab20274005801703ae442c88f8cad1a1607d47cc8cd8a23f442c005801703ae012c00a911f01d64486625810918d5447e04e808d0096005400581f501d60a8488ecc7102123142885c00b002e075c64f880f038a229a23fc6152216356402682ed0c6611fc88c8cbca227027c04691129b5b1e14026800b002e075c3d381c51b59446e026804b18da01340848c4c993f013464f5119809e0134025800b002e44542c181d72232446c3c287a7038a35cc2518daaa237002c00b81d7009a012c415880f114e03d40e28d72a233002c00b81d7009a201c44781c5193d11fe6ac86150c66442c176847f222a445e2c0910ea22b1e9444684bd10e911fe6ac809f011a002c00b8d0b0c2a11fc3198cd903ea32b40eb91138b061202888c6150c65443e41581e1115543ae875878ca21b0a44427510b9ab239d2884c4a310d1209e44881e1104d441e673810b18e544166498c530096440e0838c72a203005400580eaa1ff026c0468199064e065287ec0e5100d43ee0fa8cdaa01b0ca480650f9824a052287bceb5057543d687283b8a1d707843d64d59a1d618c46ac50ef813a02341504d599ab20bb487750f3868643c618f837aa1df005400580eb00962234415880f0f4a039407a8d468ff735343bc47ef838207143f747918ff603943c84d59802a002c075809d011a215c40787a501ca0a841488d58a1db0134025834f055a0baa875c6150c6a13341fd8ce4a1d31eb43cc83c50f3d439e65281f519a121e641281e110f14396027804d21c7146c2bb50e1809e338286fc00b002e075a86ec09f011a120286dc04d00960d14170447f8c06027c04e808d053a3cf423f50d99d4e18541b48634a0bf18ec82f50d78bf617fc0dd50d584360854869c2ad21a30c8418b50cf82de03fa1eac46107a91ace216866f871a107226cc61d0c95001626c813080073af40f5400185fa088400181190002001433740038d263b34359866d0402000c03250cd864618fa136c16504da0cea337c25d0cdd432e05b813500f543261cd8600a18f0234045838d007a009a862c26303c503be09c80eea187211431450c1832211dc28750bf865242f60a5814f01a204c285dc45d0b420e6c20f50b9905e143a85bc72d0d7d42d607f82eaa01f0c7c80750b392f2039446a4d4d81ca1eda6a0cd4d1a9e128c6a050b1809a07b400e80a68e1f1d6439285308e170c7c31f45e58c36192229bc6090c450ef61d083bd093a17942f4853720de0aea1dec70b0e1e1ca436383bca15f0e84856c5170a6142ae30e83450c9942a685487290a6617842f386251d6e0af2854c6c50ebe0af4853c5e30c493b9631e8ee4a00b14747b890050b4d429620a843ca12b146c84a4ffb8a8e151401f8ffaa003145c8008592a147170428c8592a1430ca42dd807904a9427e23b806f1d3618f421d509d874e0ebc013509b8072020a7bfc06100be3dfa84cc6ff0e85425e6f68d39044237ea7b4c06100b6007c0068f69087142562bf8544a1270cb43255091844a3492847c1c30a714236030805d09c5422e1318672a1130adc300508788e6144283fc06100be3dc402d801f001a16cc83f50858b7e193a841c4ff0c9d420675a8ee6a0ff10f421d8473077141f615d907b8d8e1d8c313507980b6003402f801d03ae095a83bc32520eb18142dc863ea0e7016c02f8255049e16e482e50718a6641be39486c4a0db0a9c15d47c3864e016c02e87c2a0d7070476dc2a71db541a675a8ee2a0cf) (ReplayFast.packedGroup 6 0x41c2328ce1096618c437d83e887cf013c0258c790a0a141c68084a119fd033602780cd19c1069631186fd07cd033602783dd222a33fc269863110f1001e1ee809f011a001c24081a5009e0334338cce119be0f7c67240cd834a0334277c04f0283340c076ccf907be3432066c0cd000e0f7473d4007834a0334003809d009e012c021801722f203b4338887f09de33cc64b8c7918b2141c0a0816319fa3c0c2238c3b005e02bc7388cd504be1d442eb821d04423414664859d042913be43f83dd009613bc62b8c77192a058c25485070282458c67a8f030fce33e461c80af117600b4653853f0b1913be277850722023122277c3df089e0274021888f21b632640b184a91e0630fc7388cd709de3c56029825f015a19f2338c0ed034a03340278ce119be324c1ef850719c903b60d2800707ba013c0ac80ed1816314c6708cdf07be33948a38671186e31740a28f148ce319c4055802f00cd451e0278ce1009631cc254844f09dd03b602780ed2202316262ec63f095b027c046843308f903b600384e702f603340d28c5d01da0f740259101188a12a463187e70959436e0258c7707be31f262ec1a5019a21fc00380ed0c7d223e86d8c5c90ff005400580eb17fd12b6256850e900f40ac2ec47e78c0618c467c83a1111e3d3443f424187ba012c6008c7707be31f4641863122ed03b602580ed188a320c78a8631228d03b6254809d002e1f9c403917518c6310c78a824101da0c8c66d821322a945d631d863d0016005c31881d11d0a0be2403c00b002e092c0e847e7895218f41ee91750c7a318c658854d01da1f9c40381c9111d45e60269101189945de256863ea2eb18c48a544ad813e023425651738a0e43728b6c51b0a891bee37d87b122931d7c3144eb989521e7a343c6e30d0d06961ee801900160ed400a800b01d606921f5c04b02b2058c63441a598c6001c8b680cd1d7206948a484a9073a12cc31883eb0df61d7c3148894a293012c6224c5ba29211a67ca90ee834b001c8b6844f1d72012c62284a918b611a40d24c5b80a60164614842d18b506960d2804b188a058c02191718cfa13be37184eea2db3ae40669101009e35a48b4c63122a70f74268514386d243ba886c1ff1c9119863308628a1db138c4444eb9801600540758c529ab3182c31340cd800e013400b9169019a454c75c916521da33646858cbd07be33dc8a18d58a1db139c1ee850922293ae602784e7009633fc63c84a10a122232632ceb90c49050600a800b028218fa066c0cd221a45a400384e707ba027c04e808d009e012c005801722da43b460a8cd919fe31fc254847d22de16ec2d984330fce08546328c40a2df305431f50ed800e44348b484e722da0f7404f809d011a013c025800b002e11f48768c0f19aa31e4250863f0b7616cc21987e7042a319461d50ed811a0f7404f847d09ce45b424f83e122de43b4669809d0016005c31f85bb0b6610cc3f38215187231967a28c64a2df311c217863ea2db458c286510da2d2001c27383dd009e012c6288c5918a62ffc6228c5f09520f8462b842f221a027c046848122d718fc1b8850ca2d30f7404e808d009e44048a98c5917fe317c1f08c571f3210bc8b3ce850539454e027915318b1459668883e31a1903b600a800b01d91c9e837853884830904393442f813e02342175163802a002c0a0c14101cd45860278ce119ce0f8c672515f864204aa8aacccf04421f9a8a8cd0307c233e2876c04f182a303c1f08c0c9e2b005400580e681db0ca40764cc7813a005c10e821318ca30bc10f8c3298cb08841128ca098c3172c3254c478032002c30283b8885f10bc23e48bb888a010c45d8cc700ae098c33986670b1a023400585b70b7214fc03f8ca71872088c03248bb813a005c45d82150b62163245dc5b90b1919ee09282ad062d196e30e90ec800f44040034557a0f63b9a2a9c01900160ee42db83b4895b11f42db858c879b071440743898eb23ad48364007800e013c62c438787ba060e00c800b076903361ee90dc800f31841ee800708fe44542698c5e800f0134626804b188a314c04f804322aa31240aa915918be140462e90db18c611141ef80b30c62001c1e284a7095a060c0d280cd00a6016402a8c2918b6311c26d86b2834b0134626809d011a09a412f8c551e2a3142066c1550cf219ec34d865b0199060e62f8c530c620134626819d034a032c62587230eae150429a8623117503360aa81e3058203d417b835b0305032e0d281a30cad001e0268c4d009631140218773112a0e1c1c48269058e19dc76f86f5000e032c06683cd0aae154c8ae4389a2a231921c3c55504d619dc37a83cd000e0e241c38edf05920b148aec62322b7195c3ab51598216455e251879ea2ab140c282915398be0f8c62e51518c8e315229dc39d0a2614ec29888a6a29f1b1435381f8a29b146c2a350fba1f6330237ec6fd0ec1452e2c6858b0a36152a8a4c09d011a16342dc829ca28f0c9c17c51458a2a14c28a1c5411f8d15e675a82be8aeb15e42fa8574a283026c04681989cef00640058e76a27f150486f513d8a82090c0ea5139882a169a123c2470531445e2dd8079087d439e1c284089dff1b043ac4ed1838a3b8a6e4ceff0c511fde0e485388f5b026c046819922091dc602980590ee230dc2168ce28c571dcc768447f88fe))) (q (q (ReplayFast.packedGroup 6 0x342c1ef8cf702b6322c06682c8832f0f9c6858197009a32f41638cf10a12191c14f849f19b10a7e14f80f6893f175c689419781ee032c1f391651a160f7c67b8007018a0454222849f032e05ec60a804d197a0f7423f8857116a316c4078cd903ea3932234c04d197a027412f83e99ce233620cbc09b011a127c0cb84ab182a013465e804304d20b1c0b083e90d0a02d42348cd88957014c02a8c41026a322a24fc04d197a010c1ba836b19b233c412f80b5058e05843b6868487cf045406583dd013e023424085051d72343a08ac0cb000e0f7404d808d020e326c08a8cf707be342c1f381990a0a343c25490fc87cf0f9c86e43e987ba154a0efc5f70bfe0baa08ac3dd000e03dc0838c9b182a04541b883e8822b0f74065800701ee041c64d81151a16026c046819303be0b262a9916e83bf11140268cbd018a027404d8043002e050c09b832906463104645821300a600ac057815b199a098c0d08ec9078e3dac6784115982a026c04684ab085e4374282863f1a1e45ac2548193026e43b207bc00701ee04540ef810919cd077e0258c72822b012c639800701c603dc88280cb07ba026c04681df022a12a467485030332204c26941df800e038c07b910501960f7466f83df22e6339208ac1df01ee001c60580e3220a032c1ee809b011a45cc672844505921eb40c9850319d2058c3b883e9009a32d404e8043002e050c1948323186e084c0578067022a3312164c04d01ee001c65a83dd01c644148b98ce5093e32940ce81df0032002c29d82c9076914ee07b8007095b038c882818f0f950b260038771018a032c02182c9086a10ac61b8ce3015e019c1c28f22893f0f7473b8cea859303dc0038c0b01c64414123d0ff0c7d077e07b80071816038c882808d005600cc0188c3719be3294745824681ef032c003804b0016005c63980c5093e33941ef844519d6337c1648163095212b466880f7005600c461b913d194903de315853b07ba001c0258c73018a127c67280cb088a0f7c66f82c902c612a42568cd101ee1a0433481df19d6013465a8c0b013a023402185531cee32940ce8655070a338c2168373186e02bc78580648c570f7424f8ce501960f7c0c18cde8a77032c24f8ce507be1dc466f44ad809631cc0268cb504be02d431542c983be032c24f8ce507be337c67591610966013465a804f009633a428182c910560b84323864519da0b9c2aa85fd0af622aa164c47f116a33a40258c73009a32d402782c70592337431187590c8e19143928ced0aaa22ac29d857a81ef077c065849f19ca0f7c66f8ceb22c212cc003804b18e603140268cb5009e03dc66e84ad19d2140c23f88b50c8e19146768555115615ec2fe853b05ce1ca4415875f0592188a0efc49f19ca032c2228007009631cc0218c930eda055405986790d061ce47ac804d03be32d233cc04b18e6055434c817e893f0f7404f808d090219e406585070a0a339c674849f0f3d19e60258c730196324c8ac879f19ce12a42808ce88cef027c0468f488ceb10bc623809d011a459c7cc44ef884a11f2256c163095203e2255c019001610941da44a581360234005819300f601f421a8e8487cf063c3fd429f86ea43ba136c09b011a3e740c942478eba18fa0d2c09b011a0054005813d22be01ea0cac00b1ea103ce7ca82988197013c00383dd013a02340258c0f19c231e406280cb01e6325c083815501f21a0c34c819519fa069405580b11876335462e84ad1f2a091a0d2c04f009631e40aa810702fd0656027804b18f20554062810701f21a0c34c80b302fd046602b81a10ca903ce02780f319fe012c63c80c507ba065408c90dd19f904668a0804f009631e41b58cef02c2013465c837519aa097c1638119016a119c76f874f00a6322409a8c3a832b013c0798cff0a0e012c63c85031a02058c25280c50232063c17c4119809a013c65c804b18f2026c046871d03260654680837506d6141c0b18cd519de33f412f80b5058e111c3b98ede81e7013c0258c7902121e7a065c04f01961bea066c09b002a04dc185812a8197013c1f38cfd019a001c0258c79018a338460783dd0032002c06580f5020e03cc64b85031a0212940d2863f023216ec2dc83b70b1a13ba08cc447009a013c65c809d011a1a5c08c825f04d2335433a829e82331bf4026804f1972027402180170cf219dc76686df1dc212ac6648213042a0bec2ce8d05023209b4644831119dd1bf604e804f002e015c02c8cc919f6167c10a4697813a023402780b520963352255c1a104c60f740f1854f0b1644d2252c04f19fa140c6808447009a32e460783dd013a026c0468043002e18c427785530c7e0dc40c9814306460ca461d821300a600ac0578067199204568458666819712cc02783e719fa03340258c7919c204542818d0102c612ac252844701960e0e3188d028197032c3d841a586e20be2065c76d034a013c67e8007009631e4062804d1972338404e80430066188c738875719aa032c12f80b50cee1a1400482c50706195a08ac04f07ce33f46708007192e02cc08a804f181e0f74268863109de0fa62a9863e822b013c0258c7902aa03140268cb9013a026c021817f0d321a5c341868d0e7203dc1608cef06ca0d6417d830b022a32221f3c879009e03341f38c9707d21bee25a8cfe87d3001c027804b18f2) (ReplayFast.packedGroup 6 0x19a315c273209109961918ff88403099410041b3836618aa0b0c17302c103ce05c80f28f5b035c8674773863e3a323b8c5b11fd10a7e0b9829e823309e408c476f82e63eda2d1c5a31d311db613b8e608ebb108420f8025073222f410c47518c92193c2fb831109c11d3e09284e28e7318f4387c1250e0713842ff831a8dfb015402b8fe48df7118c13d80a68dbf17e418a46b5839208b234cc6990fe216c43fa46998b7216d445c4685831e143a33cc57d0c6a18cc2b9857104fa0b6422f8fcd0a9219d60d481ea8b2f0ab41714229838a14ca002c805000a16ec14587dc800b001440c85b31009001633a873b0d7a08a40028302845319d416d87410b82176a002c0050fba16ec40240058b2e207c0298057000a08a488c81c30afa204233ac597103e01648518fe3060620442be85b9223200143ee459780aa016402b86790d0a165c2df86770ff2183431287590d6e1b5433a88190b82166418185e70c36192c1968343060e1ff233ac05300ae1ad22cbc05900a6015c33a85db0b2e1f743a088190d6e16c434c46b58b6a16c43ee86999022070c11446858e6e1d6c34286250c1a1fe233cc67910321a6439b875b0c4a182c404469980b2014c02b8fe30b3220442f085b90c4a1a643ee400580b2014c02b8005103e08ac35c86b50eb61cb431285e10b311a663ac86b704551a5e1a1864a8d0b0b6c3a085db0d0716fc33bc34509b1001610e805300ae19dc17680050e761af411540058b1e18e402a805900ae165c8518fe30b3216fc18188110a2615f430b85e521b2192c2b9817906860d1c12381eb1d7a367401080048cef014c02b880105de08ac33b86bb0dd60d7433fc32d09b119e602c80570b6a16c414d87dd1022074c0e18daf0b3e36fa33bc05900a6015c2df86750fba08ac35a872d0b2e20642ce859b0536379233ac5b90b6a204440c8fe305b619a63a085da8cab070c805465384e207c20fcc1f920161c9435146378042003c0eb462f862e0c741908e988c570b5c0f74553835207ba29dcfe10c4d12ae28e85b10a8d129631b85a8893f177c815862888d317fc173442f817602021f5c45d04f616942ea43e9834243121f3c4b7090e12c21e3cd0d1d0634421c3cc9d1886320c33f8c62859342642ed429f81be0012136c1ab03a9091e0d88e9284833e8c1ac41a58b6614a420985a6832b06544aa81c512c506560e081c312f103e60d481f281ef082c12840f3846600e403d40cd8c1214543878624819712dc4464007800e0334065804b07ba013463f8c6d07c60f8463e8c77190619d4638913f0055001e06680f707ba001c73d9136805707d4635400781f21404283804b019a03dc065800707ba300464083eb048218fc079802b185503ce227804b011a002c33b904d034a31dc2148c67070231ec06384090e06045a015c04b019a03e460080cb01ee090431f85070a0232041f58c69000e00ac05580f3043a0ca46a68f7881e70334025804d18da300407b809d011a065463581f501e631c2120c3dd0c7a10bc12040f9819a012c89b80cb21b603e489f8c6a81f3012c06683dd01ee032c86d8c47226e18c462d8c71009a03b60fa8c6c819b03e4066800701ee032c123810701da454a11bc13500f903b61ee8631046e03b2123c0cd07ba091c23f84d2848f03e406680f70196091c3d8863101da1e7c28084a91a29091e06683dd032f188426840f9819a03dc8b480f907ba03340cb8d0d046f45cc64e4197800e041c06680f701960f7400c800b032e18bc87a90e8832f0f7426880cc81f3001c0cb81070f360f740038197020e1db405981550196311c07b809d009a091c11b8c43198210b421a8d0901f2336c1368f9500623bd465840f9820e097c07c426d81960e140268cc1000e041c0aa80b3048e310c3b680c501ee027466d8f951dea32c43298e7e848f00ac7bd4237819a45a407b419787ba033407b8197046e091c73d8c9c848f0064005914121fe0ed41ba8c47009a002c00b863f086a16ec6188c351e8a07d46174237832e032c1ee8c47019a03dc0038247070e08dc62184a5086a063c1364237988e18c489f82370a7a163211bc631088a026c046804d0c7e08dc1b8819304da0ca41918137186230bc61a82f3198e30b4018819d016a097c160876f078d091e1ee8f5f1939065e06580cd000e065c07b42379f2a0be20cbc02b07ba3d7c1ee8c470aa60064031819700160ed411b80af00a6111404e809b011a01340218017193a330428190451a2a0dc40b1819306520c8c03382130cce422c667423787ba135431882471939065e23283dd0032002c1da8553087503e60598155018a010c07c817e83071974314416189b604b208cc309046d03e634c86950d0619cc1e180f8822b124430040cd800e0334065810922ad03360658115019a0f0c3cf40cd822a001c066876d1936013465e80f7019604641638cf102c214443d2416182aa013465e80431f42336412f80b11eb104663b68155009a32f406283dd013a023402187390d02058434280b3015602c46858c4119b219dc67b8381006604646668233053905860268cbd04be09a466c914319e1033608a80f70196001c1ee83e71a160f7c2228cf708d2065c14f818302c203346784183818a010c342805300b23104683842d03050a7e04e80b507d103361ee80cb07ce)) (q (ReplayFast.packedGroup 6 0xf1471e46798a3619e28f9c291093d47c623184fea3df036c08051ed8c36192a8f5c5bf065a3a9a75fc4071d7d108622d8420a3d30a2c2ed51e788a210828f2c28b093d478e07591bea397049419191caa3c346fc8efc0390299477684e8544a3b7091c8ecc2d90629475e14885daa3ab0a342ed519f802200848cf51c980420094248474ba3920c8c3a5916fa30604948b751d3875e15223a5d1c90e9644648b082eea39717fc24791470022467a3a5d16d0afa1d2c5da5161869e45823a5d16d06462e9c092916715be2ecc5d082a703c2184428c85c10e951cfe38f873ea2f700948bd4661873a19828e4d16d150e47248e591d18646473e09291838686460a8e5d1cb22da2eda8e6c45b083d472e8b68323239204948b38ae514422d345d08adf051a12dc15383638c4e41f43b180e30dda0d8c0a451c9a2da2e9a8e3c5bf0c9147160e08e44a38709fc0f5419f833e00243578f08a30b06ac8c251c18a3615228ddc32322ce047409091baa37f05240a680b700fd46f60088025076946ee80782470c3a42d280dc6050a36406a8dcc28d0cb921c60038870a05f40bc312515b8c1214648ad853691a716dc03a88d2a22b0a2c88a51b78516089a330c661093946d6153860d0599467e075919ea0b3016c030808b013241628d9c61d05e146c60038798a2f70084248917aa357464418a508ba11646aa8d7c05d003a451a8d6c0bf1d7546ae5cb84b5179945be30a834322fe3a9c23184ff012a45ba8d4c421234f116c22e9004a34b14642e08594a34718343058a50a34323fc25f8a92a33f0c8c8c68317233b05ac0a4519b862e0c6402f9190a333017402f83189cf3118c73c5197811602540cc9062a32b0c8c8c88027232704848a351538646459c090832322ce454c08e80fea3230acc15a8026a31f14840dd518386320c5c02f85f9230546360a4814d016e06628c5c28d14913bce779843ca31310f405d8480a30f0a341ae518584de08528b7c17322dd460e1a18e9f0632460613d864a95cb182c3068ae4a2a70ab41a7861d22a60baa2d1c3150b4618028bfc3430c9945f61c6841ea2f7181415985210c0145e60c5837aa16b0cf415690b4a2ef070415c51758aee15cc8b9c46107a545be05081791d3d34062db8d00a2db18142db90cca2c31864156832322c1331e66386b88f771eec05351699c8a1aec375835ca2cf0ab41a78316a1530ab41a783148fef07243fb849b215145960e08fe8a2c716fc2ed5161862e0c5408e8121048e42d2803d00f067a401a86eceb50e2521e618f887921b940e614681c91ec51b0672f87590bce1b023fbc1c920721fdc8afc5e3222515e62bc8628a2b341bc8055157946e3fe457b51558a322fda8a9c2470629451e18d831704f208528a1c32d063145062fe8314a27f3974311513da13240d2838d071057d44de156834b062944d630182ad0c32180288ac1c1044d197632e8624a1ff0ab418e5037a06e42b287ec28306c543d62438bc69deb039477a50ed807e0ee2874c2a722b91d760e18e5e8ea302dc03d47398e721d7422e8750a1bb0d0c36f50db890e195a093c12706a6138486cc5f70c993d9e1538f66a19f1c7c3ab4fed82f63fb2864c5150c12397a862c2a70c22195a456c54d0a8e0ec44564eb3865a3aca84cd06f057d422e25b84c116fd417e26e8600a09b0394465504b83923bfe77f8e4ea093189c3ac87251d6a40d424d82be9f7b0c8c0928fbc8f7701bc3dd5007848e165a1b1c17b06c5401630a86489fff18243124ff983923fa615382b88e1f0c8c3874fe1873243227eec4b717913ef62708fb78be218fa7d1c45d014d3e8618f82ad067a0c5a7bdc5f709c13de601b807c9ed741bc15e4f5f88a214227a8c0bb00f93d26196835c9e8b123c09484e09e4707148054f1588a2107a786c34f1e1718743264525855a149236fc6df0c993bfe1538efe9e073b9c15d82a715813bd62bc86269de7108c228843e9dc30c947ae4edf8e6e1bfc8564ec98902445a43dc00710f5212600388489d73452c2a64ea584de086a74cc0210046086c05284229a0f02840518d069d271b54746c1131fc93a0e0118e7f802603aa73bc475014d398607282ba9c9b0a0c1b14de59e1a189a6dfc72d0e7d36761cd84229a9b11942ec4d158c36146c2bd4d1388ba09ec6834d098c3615ea0dcc1b90356151a33fc5bf0cfd341e10d8025084514ee304853b2145341625b84c1170934061d5909499f705bc06b812c99df06f42a54ced9dfe18a243cc34310f1338e3ac8624999315f428d8cc899bf15f48b64cd785b61d042ec4ccf8a2e08a2664c6170ae1331e36182be994f1afc15c4c9981ea3a922bcc5790eb1316e28b8c5b215d325e07288c8992b40441b14c899de61892640c01303ad31ee2f6863e98ef005c04e821a98bb0a5c12c4c5b9ffe166262bc3c50ab1311e23984c90a11310e3079006987f0eac2a54c3b88ea0eb421f4c398d8e0aea1c4c3891c9d30b61d881cf0a9530ae0b380a691a70ec421f48bb81ca234a401c0071005223e13782a08f8f001c3e3487f836209dc10d48798c9e193430d83ea903f0244047821b004204aa40cc6150c991d2e243874a90270aa47ee400184c20002404c63920bd1ff60b98fbc8c5f17f431743e78c160f9a07bc5b501ed1fe60238f148fcf18f480247cb815e) (ReplayFast.packedGroup 6 0x130c25c8a12927f130c25c8b84925f24bc25a893ea32728b425c88eea27b1ce48c98323235e0aec2fb913d240148865e384b912911c9e39382b8a43f07f490f4e27824a139270ecdf91c3a175c713521f880e166290eca4703922ada438c8712096486e284851109ee20ba8ffc5170b25474615d918d8646063c1a19034a2a70a0c2df902d0c5121c600b821485670aec438818f056618841918343237640d617a837890e30acc43882ad231a454c81a518d90e20ab415282b3231a4744908851713e218343dd8493206d474628b8a530c1a393c81b875909261d328c6c87122a717fc8e582baa06b40d455148718e720acc438915315461fdc51a51538a2e46344f286290eb21c9485684930f76454c4f8518d8a2e0a348c68a910c16188c3af87630cbe1bb42ed85bf0b8245bc550518d839241228b7c61b1e92192a86dc34f09b121c6159873914d62d7c50481c912950b4e2438b52856721c415982ad0bfe0aec8e58be9154a145c5e3848721b50ace8b7918d05760c8c15682b5056617f42fc85ff23960b4c0c7834323a10b4e1698aa316be28d45c781c9051a0e848e7d2190a71463615d8323055a0ad415985fd0bf2473c0c7918d061e47461bc837b1dde44ac753920504ea175414e806f08ee053c28880eb0c62004c8ba42d389920b4a8e7c2bb055a0a942ff91cb2302145c7b58a2513e2473c50a4f6ba3a207248378ad1121a0e840728f6aa3a3145c5488a5314f6473e24386130e6a42ba8e5c4f31179315e2e08c5695cb28dc5528af71722072415383a115c9465e23984d0a2c3185c8b0519586960d3474d518d8576063c19191fca317145c0e482a7232d458626491498b0218ca895c4c9210d3a6e19191af057604948a38e9b002e029c20684f10e9d21c639c887122de2eba438c8710e722f1c2438be90a2e454c86d8aa490e31ce415d9193064646bc3018615240244f430090e9002e0064027852d225621c2874c3230c0618548a48351068643a4300515f8aaa0b2a8abc32306a6047418b51438742423a6bfcd7f0c62364a86dcaf721b6455a874c11d0c06458439c8323235e0aec8af90e9230214b400883b922854606264882ca2df0c8c2de8f5ca1d30aec08e904b0646149c8ca807522de13dc4178d9d029e00f4874516f8c92143c2e8882ea2bf0e441cd90e8a2571324239912aa293168c3255143a1d2469c211513d823a0c8c2fb849100320e441cc90e922270d448c08314a1d3412c21c813500de143c27b80a6a09711dc23780a68e730aec19191af024a13cc18b9147024e1d3c7de8351002e1ce474d919f014d40d657a904b14693dae0e48f6b206943768af85328ebb145c3ae50499d3e14ca7b3c5171cc52b9688990348e97182c3068ae28e271adc3734363851607ea15dc74b06461c4c15d9183024a2f5a15dc7130e962f5c15d87130e962a9c5b18a39064604948b38fdd15ca2be4153828d06c50aee38982bb0e962fba79bcef908d53b7e90a8e449d3f1ca48a44e7f9dbe331a549c1c31297252c31447bb8c1a43a2389c3230e261eec73f9167024a07145ed8a930c162efa73fce7f147a2f2c57e81c9096e3bfa73fcae50a2e2a4c0e48a2713e612dc24390e89527412424b849922791eee19187bb22ce049454e47bb9526121c38984b70c162aac28b89e714aa393c3ac8f670e9a1eec543471385760c8c5fa8a3f179a2ab40e4871315fe459c0928bdc9cbb2c2c524918b054e07247b18e5d05711eee15281250f75397619686c506321aec721c1fd044d2f26311894b9cba419249bc4c5096e24da459d179014d22a60e48713854e145c2438f36895f1cac3548e4285770aec389874b17ad0aee19191cf0e961c4c5eb91610e261d2c57c8bc90e962a9c15384870c26049445491cb231a252c45e80e3097203d427382bb21ba12ba389c71317b647443898b67147a0c8c1468e7f15560724459916115fa0a9c7b1911f065a2fc475385d31d3e04748b74e7f9cfe1c4c5b38713147a0c8c1468125155607248b087bb15fa47fc8a18f6285930a441649064a4331cac39286ed0e820d748f585daa3270c8c01091929e6f184c79b8fe8a32f195c3919064a2df206490284fe8e271c4c51785170e2645847b3ca9d03922efc5778fe90c263d9a86dc613054e3cda389c1250646460c389851722c20494191916f232e0a9415a91ff231a47f418c80e302f60cb415d86bf1d6a1b9c1af8ac716aa184c86d4713a2c2049428b91cb152645bc52a88ff117a184c07a848709720a94273874d0e2612ba730c2a71cc146361918149231a02840b58e9e998f145c2ca422d8392331c1165217838a41ba90ad0650d7a1caa837cfe920de4192909c2a724230724907d11320c948361468e4b241747d41ae51ff85660c348ff52098a3218442e0920783c2156a902cea708c620623ddd19f064646bc8a3831b062e004400b802104f20d4c3dd519f89f61034271516f8646467c8a34e7788ba3f84211446d88da39da73fc32322de39fc5d351e3838a0a9c88f4e7f864604948e591e3117a13948a384fb09fa0ad420f8e7f231948068a3831b00424802901c39707b548060128491036d47fe753827b0429478e008802123c547f60a48fa9029547ee13f80028e971d2c8b68a86a3f3160c88851f789ce12ba8fac65f0dd5198607186609c7b)))) (q (q (q (ReplayFast.packedGroup 6 0x1824312875f0cbe0f348eb8856879b0b0c04f809d0baa22ac30486250ebe1cc42df87591d6a0f34887855b0a2a229c2d88605101e129c3858840894f181491e8e850fd50f3632d87a510810b0e6e683cd013e026c0268621192a22ac30486250eb21d7c3ab87310d9219dc415910f1842170445782c3059a0a94155884106861dcc8418ddb0c9e136c3b885868587170445783cd0cee20ac196864b0bda22347c5809d011a013c026804b053a1fac1458dcb1aee154425382c30e99308633b910f105622ac04f809d0136013400b8de10ab630842c385130bce146416688af065a1dc42d8864b2106193c2d485f909b61dcc74282128f4b203c3d280e51dcd344e677820b228133be2da8fea992b001c43a804d009e15d42bf88a7079a342433b85131056183464a43cd809a013c6778d15114e15d400388750b0222d40658d13079a20aa677c857011a027415088ab19de11fc45a86090c4a1d7c32f8e0899df33bc6e6c47f116933be455808d013a0a840268857052237442e088af009e372c0258d7719de128c4464cef90ae22ac30486250ebe197c353800710ea023404e82a10522373c0268fb9114e14742d88e091b9a07dc1fc8cee9c130a440278cd50aaa176a6e7c04f009a382470185551b9d3ee6310804f0a5e03342c391f3073a11941ff4d1390ae0a44046809d054214bc310804d0582344c4578fb9221e161c6e74fb9809e01342918d089a27183428b8c959cc6203a1e6c04f009a012c30f83cd0af617f4175832d0c521d8c33b86ed1dd2215a1e6c5cb115e145c1e69048985b01e47dc4b078b7630b257ac5a51a2503de19080f695c316cc8524ad78b72496a33cc6170cf12b2e64a8ee695870a5c14a80a693f30d0c1bd8297230520c693a8ac3106249e44194991865a3ba2419c6150c920a0440c483195c22b0c4188833209613e456b8acb10320cb4232920d13f22644575c5bb06523d7256bcac30c2a2444570847315ae2bac25e847708de20cc418926d0c96206427c8501014e174c58383d9078a33fa561c91115c211cc575847708de119457a883310622c2c729875f0cbe177c1418ac324da0dec193899095872c2c56b8aeb1ca61d7c32f87591d6a12f45658a5b1c9627e417985bb25063b9c561885f09a2308a941c0e3201a2642940c5d92056394a93fc61b0ba6192a7e0cfc10c9d49f601e83b4a4eb2bd493c850ea4e713e42874af5a4f249d4324864d050220cc4188af5105e264257ad27924e649d4326816b0c920a041ac809308ba064c3a78af4a4f7192c13d911306320374096527989e62bd293bc19124d949d630a8b0b24e62b2c30385ed02f618943b186ed1e0a27e493a863f0652264293ac5bb15c12116422862486c30a341b05273831e2642938c40d09bd49be13a9042a4db0d241a380a69dcb0d1c32582751dc949ae279850ea4d3096412b8295043531760368c5ca4cf16a43b6857aa4cb016c030843ca4c7017403084e481c317dc2fc80e0800302b400052618a9a151c28f83b4a4bf041c638456f8ade180292ec327031e053a92dc521039a151a0dcc1b9043549660b38130a4af053c0a580d11ded49561588130a4a305ac0a3519b804e04848cd524983fe089a91bc4b709822cfa881cc932206314a85bd0b70b2942460e092489bcf087c1ae4db380ba017c18d4db19bc642446d84d2f80c24942694c179062d34866908de71a5e088c6e04d219a42087c1128d289a4334841108db2a377048c8dd4f0f84de085a469c8d31e1d1f2e28e8547246e00fc2a2402f805e1f2a929c17102613f4e0108fd2a4a30e34013524f98be31fc64dc1071935493613c821aa4970e6420e4fa785ce3e9c171416984fa07b208dc11b029205a40705249a30e40447715247882210da0d7c48f024606bc8e684e4835f137c270841f024606ba922c11f09c1490e2fb9174a483187c91a8600925b24b4652523f838207da91ec1c11dc548ee173923981b6180291bc51d0b5a3c3c2a35235855e48d23b3c0390ecd3a8e7518628925b24b466852358562009a919ccd5095231c2918cc830952340a917c27f03d948b66f78e2d05fa3692496c1f51969246e48d892ca45701e421d52298bfe0b8a913c03d01d5489608f84e4a447034c06a8600a4430bbc31a521385620b8a900c06d0295474641780a700da42fa8ddc48f09c146be1978f62a30316d4194913d8c0a18fa874c6430c013e0e3028f8a867f0cfc7c14f8b8b6a3a1248dc4b7098a246a7b5c4b7098a24d272ec8bd0e9e2b96246841e8e731ce48dd82b30e7212cc15d818f0a2211dc191834306f62b948e84b5784ea192a572cf8b1d4d24f622f840290e312dc262893c8e730acc25988710e7124be49784c309722e1a496cb570972248a438c323055a46bc15d90a9069e13648ab827b10e1102e21d8fc908161a7a39cc739056624b449fc4b7098a2392496c4b7098a24f447d9213121522a6213863e8e730acc39c91930e720aec159918124451ce6159832311521ce455c8b6d1cba04945f44739857624b423987390bfe472c5724739857624b4239873915c924b615d84b30a1213cc91048a985760acc8c088a9127e24f425a892c91530aec8c088a921d217fc15291cb1ed522a64018007104a22a443450e98c2a180c1918739227a43a49005223a446239425a88e2a447) (ReplayFast.packedGroup 6 0x18245e14fa38c1618242e58bc29b6b13149984d3180c2013413f8fa29a57018422d90409a4736d46988d23043e34aa998c4b917992536239843e926f24dc4a6532f82e604c292ac2ad24a931ce6738c730212314a996d22f0b513f6e1938fdaa65733dc67f53298c321eb417251078b7611f2649d10719254c9e2dc854aa64b16fc68a4f8f8b62084484e8f8ea64716d410585aca64310547c9531f80f6024405d8483042949462d985bb057548ae05d807aa08f16ec9154de98502411a6e1c32706f536d66da8de90446370a6dac225044236d281ec17124a108ce05c823320794c7679e847c9d7b3af40f64253888a0f7c129531b8a3a152a763c0c11d8d372e2d084e108451bde32086008adf03ec37b8dca8ad715ac2b75319a1a2091c18e531787e63d9298ac275014e0a8423190aa9d8f09d476347078e0e11aa989c3df1ef948e60db821aa023148c2d285729d13036491c439988b60e622b0c30906520a4a2afc5610abd342e8c3901122ed33de67b83df1a1531be1908e88989f313c0848c6ea62323a451f52c9918603944aa4c11981a4b246084c23899e308a987c03f07754b2601c8605071a4b22984d30f0c064c22987c6050c0612dc0e28beea61b11841ed530b8c060bc46055309896e2ab2829d05520a6095a983c60305f2302a982c2f118493a26744817106294c0e46b80e512f54c0606e812aa5ff0aa47f352fd9ff60eca1f6c3ed0a894bee17c82e48037007c00d8490a5f3088c1108d4a9eff16d47bf50598b7639a22b8c5f90bfa15c261ac1ff252130ce2db905907564992617cc3325f230bc10f8c34a5f308841118ca2a5ef025c04a877d06b14bd602f805d069e43fa979c05f00ba3282661c05f00ba0c8418c4ca1863e0c62619cc331942089466152af8c36148c95748ad8b6e22b2978d14f05794bbe8018f9b08754bb60128023056d4bae2db8544987342b481b872b0bc630e2974c25704b231dc796510f80461234272910f09bd44fe89f90ac91670ca445952e7881a13c426f52e58b760a54561904b081a10ea094c51d0046082c15a8cef1ee23a2422e812908394b8e02f80611ee14b86105832101ee4b7e12b92dd817201f2189c3130c014b5e30292d6834717cc31d8db30ef906760ce81a305713b6e3068edaa5b72a9c0e189e6a5b307140e08a38a5af090c0e952d58bce0ae2969c6050c061632968c1251f4122ce56188b2879710a405d83caa59f063c28647358e6a14c2964c42d077510c62008403259210c47e548458c1a2112966c0e512fd4b2e262893892a325440728ab6a59302ec20152c78c3e0baa962c2a903fe0c12961c5b50a4616a2960d0ab24de19da903c611240d4afe6ec8d8b058e3842817c5190b8240ba95eceed247d4aee189876f0b454ae6153861103c245dc2ad871f0d7d4ade2e585a8a42b485492452b5851a486276fc1ff1dbd0e661cc84d708454ace17182e702ea48ec07f52b186ba424e2df9092a55f172c2b852ad838a1b02955c5cb0ced4aa62dc85468cf33a9c33c9004a4df118c93752a7882a1d3a952c46308b63f0a694c1731a5143ee30d85cb0ae541463028f9d086a16e48284cb1a1f632c2024c045009231e2702c44508923812951c63d02954a86012801d002e004419191aaa0bf417c18d529f8c1a18920b0c5b504160c6418a85fd01ba05842d6454d8b6e153294ec0d101aa138294dcbd509722542914c5f72451367e02b80551b3d19f60ab80b30cf94a662ea84630c994a5e13d821aa52b18440f082c2a527114c1ec52919c920cbc757528f9b8a37ec0fa8dd8a51b49b4326528b8a1202fc2864ab38382070c55952898fd6177a4fad28914ae07044fa5289838a070c4ec528798e2042c66c5285995a042c63542dd83e207b416e8ebca5070c9c0a55279836e084a93ac17106223eba25dc4bb0c16188c75b9176a4bf35bc2548d68a4b718842c652038c8e34221e5c45108f90e161c2844b07954736306860b159d464e04780a308f90c061558300a2533cb480782f4a21f05cc09550f782ee040a705d25f18a1374e6e982c71c15439619485b51eb9437628d857d0a8d11660d8827703d50e4e22c839307b50ba61fc82e89a2b16c468a42d1808a011c16850a5882a1392815c4f309c13fae13f81f09fcf039487b4f5f89e23d7c26f46c18d82178486e46c18d8218927efc1e703a13ee62fd84e109ca0e6c8e648e9898a23a27adc93f23253b4e2d98f5c838f071c7714cd799ae164a731c4c90c6538262aa8e1a9bc3059c02e80bf1da50dce1b981929bb7059c0954dd18b760a6a6e7cebd03dd37360d983db2406009416e81ee9b97112c1c283c886cf0d9c31f4d7782c63d6a68ac51d0b51325642b86e6984303ac92748bd8a4633ba45ac2c105e922be089882a915717e42fb8125117a0c8c7ef48a781ea31ca446c00710d121d62d2841e90af1b5441548418bee21e426f482b85520c02407c09b002a1c2c31f832702551fae81586248f4b041c64e43cd8552195a166c04b1a8d0b0e155832f0599032e1e6880f000e21d423f88b50f4a032c2bf88a7038a0b0c457851720ca398c395860d0d8e20ac771865b10810b0e1e685cb05851e9630d83cc8aa30c847f340cb88fe22d440783cd009e01342bb90e50a26229c0e280cb2091129e0fa9128879b373445582c30b7e)) (q (ReplayFast.packedGroup 6 0x1bcc7d846fb80be1bea3aac0550ea949be0b8830f26013c4e7898622a4d30d0c921c31f062948ee78c82eaa3bb130450b519b808a011c6bc4e099c5638246ec4913a336244c25b890aa33712e42628aeca3074be4614517989e2138a8acc64b24de1932887c3431b853bb677681faa1f7082c68a4ed1a2b23b42873c46524d540767f3901ca177071439350818c3a13cc326505b8b9e16a2828c35524fd40b69a5857a992b044c64a500989560eac2c54ead865e3ab494a4fef8c7a3fba7dcc173025d3e063068c649ea7172c7e14f2b8afe45325cfc5cb09b22e7c9614c95992a0d7a755c3ab2635394e0b58f269b1b0cbc4224cfd821a31160858c448da3114c3684cf7a1021b9a1f9cad723b90fb61f983ec99eb4a2c0c9850c91b74b3446d4301865e0c02679c2a9193707149074c5d8c7a152c98d8fb887e3152c1f88546987742ec26f47e78a3a18f42a38ffb0fcd2ae62fc85f30bfe48e22d7c5230b5d2ad605f937a8d974d743654ab18822443a0b0c32102c12aae1939178835f00840d74aa3864e3172497c5fb125d22762db889c8e7314bc39c42b38a5e0aca000c15d0001112e22590e6890303042404a99888a4c4a546c0c11f192a0602d8f2a94e7148c87d4a6586a249ea52dc323233527e6158923a92fb0c9493441af801e06ba497c48d248524160848c9a90374d944974817863e460a093c4fd024d01ae0358c3a902b02dc7e54237816e08da277c45109dd201e26d869e8d2b13b438b869488d317dc23447eb8fd633dc1f183e119e91fae9958cf307ca33f238ac5b708e60eac21b46cf84fa07c2143c2870b92176a366c28308ca177a165c32f05951b2e15d85bb219917a629785868a630c7c4fc44c783160dfa258c1ab252d100e30b8cc921c6453413f867487871aec1174367880a3d4c201415182a22aaa0ddc1e703750b2e1558eaa82a30b2c0a842cf864e3e047ed42cb89e62a8a0d3d02d0c4905f62dd885e82a3131c2598815102e206c1658ab9099220644198a81120a0cb454c848706ce2a34825815106ae0d241a98a5b14e6299430980f505560b3c36586cf0d9a1b543a687150dd239240d384b102fa0d7412e83c3051a1ab21b3c4c705962ae454c90050b7e132454088190a1e14c41b38a8c8a630b2c55c8833102e206c85c897c86cf180c049934f234e2ad430783c506ce2ac428a83a126ee4024298436782d616dc1b38437087641440c942cb953217a4232850f098e12cc4828e530fd61d5c2df86c90e22192432785e50c3a2ad41658a5a8fd7394c3af865f0bb61fac0c7897c8bd317a452d861d0c9216fc54c9281120917a626385e90b7e12cc4038e4e8fd70a4453945e9898e12cc32785e5156a14dc3ab86c90e222414165ca99065a1834160862101ea1dac1658eab0bd20aac2588a650aaa0d0c1798d8c898f205c40d928b0a1a142423287eb14e642ac0c4890514b62a6407a9379065a0d1c1a1937b1caa29948028a8105562ae4263905aa6f320643278ab90b7e4a023f5c50908ca1fac284850d2516205c40d937b26f2401455c53799036205c945850d0a124dec324860719124de29bdc4571bd14de67f6850c8fd72064326864f1572181c2df87eaa6ef14542ac537580e2102a9b9c4f320094dc62be910aa6df4a2c23e8508a6db072488f443d8b6e10441d4843c8903115c240465189fa138c26f81710bee19429b5d369014e13f4946536989f63e422d7c5cb1f8616bc2da876ca6cf09641278321252d4d9626084c5096e249a356c0570d594d8e01e83b8833302f40cc5099a132402a838c1c520e14d8613e81f2a6bf0a446fd437986f219328b1c65f22c54d762d990cca6b70d0c1bc917ea63716c498d4b9f865a2e7a9acc2ab0e991fae3f585d8a6af07249aac7251d6a4b5696a8532a6a74c842fd90a4a63f136c21d417f82aa05fa2f5c5150c1e17aa393c2a90e4d0dce05e83728473147499085b726362b840d5803704724c7a9a8c5651fd54d3e30d84f70ba219229a6c3ab0a990de61bc837724de192a211c45b084536c603182211b614d2e1cb83d28ed300443b44f8584fa3e127c4c0911f114d260108025237a22b41dc5347816e02029a2c61b0c993c9e793864ca687052c01a8148a68307fc8d2533f8b6a3b827a8c0351ea14cf601a807ca677029413a826f09491ace2d6825708ba1aca99cc4f5248944e62d99138a66f17b479e41a5804a084c10c827b034932466468c9103ea323a99ac5b504160c8412b5205953e279432a8aa0a3a70d0c9024bbf8a3615fc8e94b9f83fa0bfa445c60b177e22265cf860b0c1a178c30386490c962b8c444888b09ee13e41968355069e0d145928b53266a2f04148835d0dce1b5417f81fd1a2a2f140ff8a2523a226f299ac60b255a2a42999c32902913e8e314810f0d161d825cfc60b1f4641045cf8bbea3af482c2ed4af58b76093c12c832115ea10ea7f7c43f0876108e1c68422973f16fc2e985d1173e3dac314875f0cbe475a5cfc60b0c1a2b8c444888b178a2d4c85584f9014e06449998f6b0c162c9444588890c1a2b8c85584f9014e0d143038b9f1fdd4cce1a2831f1f42403c156837b15861eb4998c247258d0d86146836123ea176a5cfc64d09f22224445904b173d3fbe30585e10c521d6416d85930b2a101c0ff8a25173e16ec7f750418c16) (ReplayFast.packedGroup 6 0x39e0fa8c04802f002c00b810f03a102762da85a88087010c065409b809a02366258c4d03ea3142021c09d011a002c00b809b053a0744021877f0f0a0a2c0e08ca28087010c04d80e701e2039440e40f181ce1fec071804d002e002c0e8809d011a0a7400c8327031e370c0a48c9101e20cb419e8113021a1e44751882a81cf005c00581d1013a023414e8019002a039c0c780eb01e2013400c818f19220c9c046800b24ba312c0a4828500fe1fbc2db880e81cf005c00581d1002a1ecc07387b70382312a04dc04300320134025809b1d0a17cc2f6834505d50a160258c01020e2ffa04dc019002a002c2dc809b04920a14075925c850b1f643e992ad0f6d026e00c8043021e026c0c783451b85026e2dc804d1962161c30f85bb0b6a006404d808d002a002c03e824f216a31da021c0430f7a00640c782f50f1a4404882410f802e002c7e28019225e075a078c09d011a0a74026804b0016005c3c281d101e2382c64840f185161f6a021c8b50096010c142810f01e2229c44a410f802a002c281913a81e312cc72783dd0096229c3b0868b0eb21c24025829901e20a3c87040f181e236240ac810e853312b400c428f99d2113c1e4428589d60064142818f0ef10a1628784730f35010e1478043253e1d5c30682c1009e0134025879f050a121c6c38dd51c2e0b1427390eb0952195c711851324050a3e3d880438032002c0258c73002a010c6494285898a12dc3cf40fb800e21a400c808d009e012c00a800b01d6200c065882118e603940c7871d1069010e0c780e680331ffc14c8efd0e320064656885d21de336200cc09d0f421c6477d804d00960064638802b805631b200cc09d0f42026c38c84a11df602340c9813f0266032c00c804f009a010c07d8cb3197232146188c9f051e0a1402a815b1e72199c3398445197e141489340fb813a1e8404d871909423bec0468193026619ec14c87ff009e32740fa8cd5190e128c07d82c103c20bdc2c0889081f703240ad80fb0d021a3408b4c9d813a1e8438c8efb00320a4465144a189420274025911b1df632740fa9120993b012c88e4719802e19ec00581d705321c643ff47a18cf60a6425087ff0096005c64e87a119fa32ba64ed0ef0942013402580ed99224a1c08580ed25091e867e387198b060be233dd0ef000e0064027804b0cf60a44638910919a919ee89980188533005c005867b009a023404e829903a232c233dc09d011a0a8425087ff0032012c148867b05f21c6464e91011c151c6604d808d1096064a33dc04d013a023415090df19611286065879f0032013c02584a121de0a4491944a1a362363c264879f0032013c02590ef052213ac68784a11af513ae27987a0893b17048ea4489864619ea1e4c4eb0e321bd47be83c90912127265fc04f009a32fc2278cb89b1f0be43ff4caf809631a40848c4890c70cbc6f38e4890c3188417c485d809a07d465e48598c1217040d34853854e3e02427c32900f216ec12c484b865216e47ae4849838a145490c8532906b350c6ae84a91ac1208602591032361139e273804f009a374c16384a31ba9139e02584e71afa128c70647ff8032027404682a10f2b0a4466844e7809e013402584e68cb7132406544e79ba6363a00cc84900320274046804d0016005c27388632232160c15081d71259139e3ff84e710ba006404e808d009a0a847ff892d0eb206f475a8ee3106a1e5432d88208f2b3fa43ff44e789ce006467544e7813a023400580170afe0a840eb8019009a24b223fc48722b90f9e2e085d880330be400c847f07ce13cc42943e7909211fc26491f90016005c0eb912d195d0066424801910c6213c027804b07ce21642c1923087cf0f9c42e85150a5e139c00c8863200a16fc3ff912d04521c8c395871f0d8e481c77188210cb620d21f3c8490032218c8b080ca8033139c00c885d0f2a21841f385bf0bc91e56027804d0ab3148c253c5cb1a110f9e00c885d10920f9c2bf88590a2e213c026804b0c16397c0d381f5094e12a463643e7809e012c918884e8033139c30486250eae1b2438880190b7e1924327884f0c3a0cb4410879501ea457c1f3409fa27217ec45f4019909e12dc2a7809d013e46cc2ea86090c4a1d7c39887590daa139c00c801501961e547d184a901ea156441085130bce145432d861d10b220d432686050b620cb416a860105fe07f42d68491082a212a7d1c84b109211cc287817b0ffe03947d151b38c42139c8d98648a403062c90051df807a477a9adc5b51fe217cc31f416f9f76035c80a816f21694cae18f834323324d6a96dc613170d47ee93683788ae317f42fc85ff0aee47ec2b84ab984f22ae296cd0550b2d37066db86311b8146fe1d592eaa29b037c8df473fa4121cfc2ed41a98a4206a42a34df790fe091c18482589a6b4b6496d4c2b80ba30aa056c0ad1a6a02d469640ad815a02bc6fb4ef987720ed42db914c89af135c22d924a9c730c8418a4e01a65638e22b7c4a90add110e221846b1df20192693c05700a6016469349379b6a24da250c4a309423802995c5d71bfd4c4e30092f9891e1234013494d8b762532966c38d0756345420f52958a2205b428452818c9a143455a8508a05f1824817527ba646117467742038342098c101452b8b6a14ac10485a895330c84105876490eb117443a46f39532))) (q (q (ReplayFast.packedGroup 6 0x5f49ae87388caf013c1918b7109e622ac09291cb0e9e195c3814425935e013c1918b75171613cc09388ab024a472c95387030c9217fc735827b1d350d86279902b15ca138a15ece810af50a3e45b84ea809f0af40278425051e17741b089ac8e4316cc20a918909050d860038425009e0a3c3c88327057a17743cf861506c22e4c43b8a17172a1c841bc851703fe0cb41a28ad305562dfc17f84870c263d5a390c2ed0e4117763e685dc851f0a3c4d6828f16860a3c02784250c0641645c98a17051a1e6c1968ea70b7e475453e93570e811e6e1ae86e726ae29f2273c41509c50a3e02782bd06c2139c30a84f30c9a0cb49b985bf133a232c147896e89cf0af41b0804f084a139c3cd47b3a4be351a273c61509e6193419693730b7e1f3430190590f8e139c3d988e28f8f281453382a903924d5c88f87410f1a2d1a3d9c4e713be0a3e154828f1fce05ec3a087d88f371854279864d065a180c5a2892b135e416450c828d06ba1b9c97f8a7e8e431e6c56946659f5e138a2f5c0070d0a3b1c078442596ea0d8415e8b7309e61f344d38b6f124a29dc24382a901ca3f9c77387410d8e1e342f58b76851f0aa480e404f86c20af4332828f084a013c39084f3172d1c865cb800721562b64155887d21821f1c3e98b9b0ff61454237926d251a4c7432785f7143616fc81588bf02261ccc5ce404f972e26cc3d98b4915b20cbc0278a1b10062e743908487170d200e27984150cf622fc27193210bee404c32647218a2e07fc390404f89e6416473585ed009d1ffe1ae81fd050642823f7c51726b110963328425255a29f2212c0070cca0af414784f30f9a109486087fb08de1fbc946926d0e821d0c2fb86070c9e0b6c3ad88bf09be16fc311840723fe34123fdc4f309a214223f7c0072182119423785d924da4212212c2bd06c213cc21284b3096e196c286861d02f648dc6c68ace884b0af414784f309a2196c284850d0bee39bc81584df1f6610946b6849b1c651f6687385d8851f2dcc15e87d90fb612cc27990ab0f9a19941b08b7b159a269c306828f0c462ddc3af865f0f191f6e279865b26de17dc7af47d996e60af43e684f30cca0d845bd89a7167a29dc3ec8acd0fee1874508865b0c9a0ca4259832d0c523724861875901c605ec36a88af02911f66306832f0c4a21143af817b0cbe14343c684b3051e2dda332c2bd0cca2e4c27989af09a24b3a3e9c0070c364d3c946466597260d8453f82bd135e19943d9c61d09a2196a332cb99168a2b54197860d05523194332865d108a038c089828d02f64ccc50c43618f6620e415e8361162a2c6c2eec0070c2a13cc419881921820d24946904b234e45e43428fae86c31ecc15e8b151636001c58686030c2a20e42799373106620642df832d132641644fd828d0bba0d5c825926b02f60d822eec007161a20e479380a306ba42e437584650bb91f1e00385ed0be213cc97390c125191ef600390c10d0a3f6c237926c8f672c743d98b1e8f6f071428a82a7218a329a3d9d2ad14bd1ec610d929704f2192a3d3c52324cd1e461938ed2857b1e445b88b19171629ec50a8929055203940e482bd0d8a1ca435d900b171a333c11491b7171e144c0fe85b3256d1e6e53e921717291e463c8879b16e21e7e2dd8ee08f231e6c5b88b190f3e2e2c5a08a7b142a0aa40e4828d0f2246bc56847919712072449480e5242242645c78b8d0b664d3c3c847a18b663d4a3cfc60320b226aa3cdc79b17211c8615582ff0dae4b6c390479b97164ab453d47998b7601e412b4791800e172c7a985230c3a21cc5c489ab0bca136474084f906aa474493344c7800e0de41a491fb1586131a3c6c0070c3617949a7864d0b7e0a046a690b88f0b4abc5398e6d0b5d135e2fb924b09ae3e423bfc58922311de62438c428ec302ec23e471986424d6a387c20b22824c8a384c70906224292384c5b3082a191c2d546f3917e4a9c2fd86808d1b1d048ea468b9d4e167418c4681882a4c8493a84e28cf713cc2fd85f509be1684275459f8e9e3ef42cf870e8ce725bc0e489ae8adb001c2b6465b800e13cc3e6928109d5195e246887509d5155e25491708a6f172c45e44eb89e61922273d1d5051a482a256c3510943173c32544939e0a0f268fa91d4859b07f499242c5908245fa087c4150b6622fc2718e67091e04aa07dcc891e09032e279850c813716d431f404fa48a3c9a026c61b268a192419685bf05fe179c2ca404b8b961792021d259029d006616c8458802f12a43794015817a223a005ce8901fd001e065801700860064026804b01f60bb400387850f3e46c48b090eb001600542518d73038a1e9c2c18d78802b006402180fb05da001c06591b122c243ac162804d1b5a160c6ef400b802e010c027804d1b5607143d385831bb9001e07d80070032010c1768015001603ac04d911b0972032c021886922c2209a04dc00b0032005407582c50196005c025924f021e063c3fd809a858b03ec003801900860bb400a800b0cb618c43cc8803111a209407580e501ea0b3207dc0fb1cea010a07dc0070086196c07d87988533146462b428f8a2a14dc3ac872526b2124c8a2410f8032012c6398375249d03c61938ed88087010c43d80f10086043a142c0e50aad043e262801909a21f1c087818f0195043e025801500163082078c0432361) (ReplayFast.packedGroup 6 0x15d2388c5d114cd0b4e31282cb8ec61bb43af865f051a4ac48ea40fb8c36394c30680fb0c461d643af87570cbe1b2438887ef107e0b4c5048a250596239a41fcbc5128e0b2c5af47ef964a245c41f84871ebd0b4e36a910d05a61fbc5ad4f5f81ea47dc3c640fb8c1a1884259891b127e14440bd80fa905f133c712435386a60d444174e5389e649ac729864c9eaf063c92e80d125053cd630092232299034e09290f923fa008406991469cbb4d3c30d84f31cba0d8408f8f269af7023c6bd4f2f8c363cba4c9c4f3269e17942e989929e6703440754e579dd6395c93584909e5f174c2b94f2d8c36196a77ecfc106f53bae2388479112a1f4c27c927f101d3b6622a84570c913b56305860d15cd3b4e306860916012b067718fe9158115c62f985709d9314643994e9b8c123a6a487c4c5121d3b1676285749d8f062427a4ea3802601ea202c42f08093a6e305860d15d130ee2fa8c3a9cf313cc73c4e8985ea3f6a73cd26f0c9904b60b9812c9cab2e2c08f84f31e4d393e0748c289c673a843b3925c9c47183415380e5098a41f270dc69f0c91384e3d6925505d53836610850a987717ec2798c3b09d5382e19490749bd313dc0534de7a61a3dd43244de187524baa6efcd151ee2173420e4271a0aa09c2125c5b90c0a0eac31f824b1299375630e923b215536fe4538191064a0dea01dc0370076053a6d9c51b21c60e2c8ba4dada09e0baa6d5c61d1886192c13f82ea81ab035491343f38b720fca6cac0911f9509c60f6827104a10d961b2863e89eb13d42874d91a0aa4cb26c7c09306cd2d5625b8b5499671874854824719652dee30e835716f5363625b92ca880b426c2024d87898a12dc49d4cfd99fa12226c1c00f00fd35ee0c28327023e35e69a1807f250535ce193814e99f70ab419e8cfa9a5f18842694cfb9f42403c67d93309a570d54053434b86960d340534d13896e131447d462f8f5a18ba687c45326950ad640782b5014d34168dd91fc99fb3fb487c4cbfa156118c33b4cb3855a0d3c78682eb09f21eb407f831d00424352278c2851655105e27884df25ce1a1420b84191e2932be3d682ea994f0d3c2444c9f88c622ca64ec06b10ed324e1908d12991b02e40784c8983ea46d2643c07902950a162628284990b063c6e142cf831e1f0c16792ce857b0af47e14c77836e08620bbc2ad02ee05cc98c82ea895f12bc32a4c5786860c7c30e90ab0cee4aec8074c5183fe0542621d2990c951cb6391872d198d30c630d8a1a9433286432442418c9e05ac1204c2b9c3634e47148e211b16005c7094c218126028c0c94c01823a229a5cec343049208fc8878135194129fe0e081c314fd2e669428c8c940b0db45024b978a2a41c25c9c34525ee22525c7c4f90baa193a5c5d25302622dee27c864c8087010c0a64b758c9a39e43254b4982624a0a5a3c4f709f22d161a3887496870bd40784b1f90f61e6a366c6cd222d2c767f4906d037a2c6e0718ad2961b0ab41a791670f5a4bea572c1c90e4d2b660ff85c1234a36fc8ea4ad58c2a286480247a1882a1e82569d00d21fa213a566c6c11297252c0a8479986521e624d6cf27207a19323e3cf3504a11c86976934a8d1717ec2ff902c8adf058c062856e8ce7264c4138f2f014d14c60b8919c884b16fc14881a6809f013c3e389ac809f013c3398343084a206475391d30c2a180c979831f058a13e43908a65014e06441bd88a7025a14c43458f5c958701ec21c45a3868645fc8f8864a856b0644288412d8ede04b415a85a2956b4b3c3cd84f910390b1627982c4810302e404046fb81ea3642003c0070df529f60038c2a94cf001c8fd4a5f800e4c4a52dc00725f1286e003932a9433001c9404a05800e45621f9c00707e527ee0038ab4859f001c16749b3800e4daa1bcc00706f126c60038f8e935f001c695499d800e4d224c9c0072171260e0038ed492b7001c763492b800e4c52492c0071bd1238e00392e49167001c45948cb800e490236dc0070db522f60039128916b001c96048af800e4a32456c0072355229e0038ac2912b001c9364891800e49da447c0071bc122360038a5a90fb001c697433f800e0cfa43dc007209521de003923490eb001c8e8446d800e11b2439c007232121a600388ac90bb001c84e4841800e3cb241cc007208520d60039026905f001c818462b800e18aa415c0071fa9209e003882e904b001c7e84821800e3baa40ec0071e65029e00380a6901f001c72a4027800e009a401c2db0e5d195e32b8d948ce719cc5a28425009e26743018703167919ce3e389ad0f8e1094301804f134e05f44d5895b12de13cc339828d10323c341968f6313051f1e21287210c06013c3658b728e43109402786030e421c0c3e38b710ff713cc2cf47c78c061c0c5b884f30e9e469c72e4721809e180c5c58b7509e6472c953812702fa20cc2ff8e9a8caf365c3188d82884b10944d6842516fe10945b98b932116013c928832317122e5c092860b233e195c39c8b9500f244fc0a5839d235a3b2232bc721214a477c24683b8884b013c21286570f8e26a440187fb090e26ac4d989b109e612dc28b8f0d13061eec4b748038642256c4d987f712dd1fee2d9863f0be226ac3ecc4f3117d1f1e4d38657800e109402783230cae1c0c2f985ed1b66455c889904b09a21e6e003921a8e07)) (q (ReplayFast.packedGroup 6 0x35268c18d48822b0e4408a4ba197420c5a75fc60b0c122f3a1f3c3e71d7e14ea7a7c39d08ca120a593d08116f613cc47683551fae19923c5c78b086d1f662e5861b00963e14325469186023d3c7244153896e2c9a064c1530192045c34882028d0313cc33d87d90d0243627a7c1fd02264d4a01ac03d006a381a2bac87f0ae93bf699c80a69ddf0c540b8831a979716cc5e541f3814a07ca762c63f0a02109c26f47a58f4a318a751d29503261442368c6d107b121f643e843a9cc3010c03f808f02613976092848d08361392344c4d5078d069629481a51bdd044634481109c5b4b7c1284a698b663e4c53485a69c0f11cc2d9843e9bf30f6c1fe4da182c636826f8d1ff22aa164a6f7c4131f25375e1e885230949369612782590b6a48e269ec58d172934367a783c699f316146754b9589aa2e5265dc3b314c532de13582631be12a2e5458cbc9913144428680c108aa11f2620d1511a2100067038da51bde38b40008d3c91af078446b43e59a2233e41f28d0c979710dc80181408f4b1e946414bc5912a3bf25d0c7ad05c12e568458e2496bf11649a88d14960307fc81743b7807e0eda564ccb907c232da557d31b10fa3dc2545ccbb07ca32da538ce810ac61dc2534c27b0425298e0a0804e94b33bbc811837a94af32f48918cac844731041118ccc9497088400b42c79c1e36241638dd6846308c48c24a2d91de12f451649f788aa14324f6c0c11f59264e7b9903f2009263e3b590f70c99260613a85d4929f2e5425a8bca85cf05a417349338c3a196a490d0cf0c49247e14c8ba092272dec30e890909e613ac332845d083e0d84488c023025524261a7908091db187427548df8fee255a383c1571eb119f67718abc84cf1c1c33e419f9fc647fc7ec8267033d1eae1978ee88f2b18842c5478f9d4610e23c5c39307f915e627985e48a9b16dc8a5854c81f703ec310857912251dde306906a8b871d6475a91648af303ec68980fb0c1a18943ac8eb5093241b207dc0fb0af224440a880e516be2bf22bcc0fb0c1a188c3ac8eb50b861ddc2bc88ec8eef03ec2e1892111b2054430686230ec61bb43ac8eb5163a24ca2e1c0fb123e05422bcd16502a10cd62db83a9248d046e0e28fe881f703ec19a89090c521d8c376811b11be461c78281570ebe197c3c7878b23e6475405985c2866b046c07d83350af218a43b186ed0ebe197c4ec918723aa127419685bf23da29622bcc6290ec61bb43af865f0af20a4442c85db06ba0cdc4fb45798c520fbe3af86a7051207040fd4335949627b40e080e50af1046e19a811b01f618a43b186ed0ebe197c14888590bb60d7419b898e866b046c07d89808237382c08d42b388ca47ca08dc33501f6046c52b86290ebe197c1598ae70522182c42c85db0cba2c0419bc5bf1ebd046e314875905b61c9428b82b3209242b40de839d02350cd607d83351c162b2219aca4b0567145c0e2904881f703ec3d588c90c1a188c3b186ed0eae1b243af865f0eb23ad4462877b0eee44c44c9829123e602cc19b83350566176a07dc62105ee253c3ca894f0f5603ec2dc860d0c461d7c32f87310eb23ad431082f7052248242ed85bf14c63ef42bf90951e5638949af83ef1d89298e4bd930320d9253e3d5860d0c461d6475a8e6112d91eae07d862105ee1eac705879585361e523d5c94f0c1a188c3ac8eb50f5623848b288f4932718347f48c890cb9253e07d860d0c461d7c39887590daa3ad431082f713261eac14d829124124d7c6fc8e610c42253c4f4910d14c645b4545499381f61834311875f0e62188417b87ab0536247c904862113ba29c41458df91bf6253e2bf84d0923f183431187591d6a39823d5ce0b01f5005642780150f3103ee07d87ab0c1a188c3ac8eb5216641b44bc47ab81f61eac30686230eb21c94856875f0cbe188417b82910bb616fc30686230ec61bb43108bc522de161a3d5c60d0c461d64392906501f607144b640fb9f461834311875f0cbe1cc407d891f0f5648244a78e791285247e07d891f0c1a188c3b186ed0ebe197c39887591d6a0a4490485db0b7e39848b78aae8b871714159c5c31eb103ee30686230eb21c94832891f1f461d7c39882db255a482407d899314d103ee8f98465255a070c15980fb13d129a672e8a8a923f29a448f4e7989e61e32534c60d0c461d6439290ad073a41940de851705b63ad47c78e79038a29a2752c2571d4a09627dec62109a2339a7d1c621099e18847c8c2f719cd3e3e7c78a0d22ca29ba7c7d065179307140e189dc8d9b1b34427491f8c1a188c3ac8eb5123e3984537496fa09a25ba527cf891055264e5e48517227e06f41ce8e78823739e452740d98202040c06c811a869b1f344c94177869a05da5c9c3431725177616285dc9bc30c94900499d803a26721cdc5fb07350606059818090d32ae443447ef8bf21fba387c3210e1d06be01181ae9573147c6f0430d861a2ae2359c6b30b51372e176932894cb028453244038afa100a4d8c05f136136c61418db0933b00444ce439b8736372a7c0c5b525c1361e6c3929a830305640c047cb8b621f2a7bed1dd147d22b68cc88ac8533183c14c4f5f865a47b273cc799243e30b272ece5d15092f16074849b1ac52d7e0a883891061299e2db8546928f12dc2628914907f17dc34547ef8bfe39e48154575a52e) (q (ReplayFast.packedGroup 6 0x79c17547ed8fb60e9c5df851b064e18140c787c31cae232a37bc5af068a1bdc10985af12fa0a543f6497d8dee16e445e83270c0a09647ce837a8def16bc1a282130b5e2dcc45e8327042616bc3108c85215632fc1bd816d126e13fc0d786291e321d646d58eb5054a2a1c5da8bb30dee0ae21abd0ab197e0d5c27f48bd936e084c2d78481922626d2040c621103618148978080885f32fc30e8fa1023a22f450d40818b5e084c040842f0cee09d43108c77090242ac14e818b01723a1c31084d50cee06bc6b98e83244e45cc4be4c77831e31da292c32719660aea111d2530437360c5a441b989a214420b7c18f064e35e2040c42f042616bc0b7851b010216e41928297052a4c9c7e5825700be46f410d8677215624ac1568d28810326dc30285af042605bc28d8f5f16f610bc78780810c3e188482b88b501d213440058f5b044632b20b7c42f042616bc31085250b720c9414a8eb90b16095c82992a9037217f42fa833d1f4205bc1754c7789a232225b9c3450c3a19dc13a92988fdb18746214525842610bc2d78f29130219da217c2130b5e1814775851b085e0c9c3f685b904a209649938073071f187c8de83b5071e0e2c292887f252e15ea3f6ceeb085e16bc31083450cee42ac65f8dd7190a370c55584d5030a001c41580a71a421fb24bec7eb16e51a2e26a8ce6885f16bc775851b0426181421785b9064a094412c9327007246f41da897d071e1492217c9b70b5e03a430282131dd63d7c310824709a210bc6ca41bb855e06ea123c61f048e085c38d8c77014a1a2a7afc61f055a0cf48078fa1048e05bc9634f5ba49e230a48fcbb516e6247c5d94eb98b163ae401c926085c3484c78c82e09dd718842c58eb789a234425a4c18f1eae2d226cacd212592317a446c2111119084e1098b5f864e2d7a109c213136d0ad61a28677197e2dec6df9008842716c43028e8526364b8c25585af16be0c7c1a28677197e2dec84082130b9e0fe415a4b5f8b6244f2538c3450c3a0de22d7ca7115be29c456e85af16be03ec193862120ea27b2446c3af074e2232253c51d1b2a129a37bc8590dee40ba736c3f707f21422538ca711c1616ba538ce6d14e218348358a1e9cdb29c4306906b144218842d78e6d01f627b619389ed09e63baa736c6210b5e16c43028e651cd929c62d78b5f01f63adc2dc8a709d6f2a1c5af80fb0b5e0c9c75b8eeb09e62a1275bc5af0c422a144f6c18f24d627b45a14b5f96be18842d785b10c0a39a4736ce6d09552d7e2d885af14e3181473245af930a183431287591d6a25c415385af0c0a45dc897895c8cdf4d3c2e5861b1ea613ac33747db8afe47021e1c3c30d891f6675b8ffe8def087c51045af81f612ac310931b0fb22d7c1d585af0b151ace190820b0d65037620a9139264208240138a5b09ca22fc06e86f68fb303ec98d8f5f155e16c43ec84b30fb63cac4da8e9b0c4a1d8c3768fd502a62d543d5890e8fb71f64259862114e21f6c8454a7181f64c6c7af8aaf1eb51f6607d931b1ebe2abc3108a710fb12abe7c08039266929c6255931b07f23e423ecc0fb095614745578a710fb2129a3cac79509553d6e25586210b1616c428e8f5a9ebf03ec25586211cdb0bc45af904a955f188480180fa842716c498d851d237a3a4482485cf1ebe084c55747c7a0aa07943e34d958ac639b43b8497d92fa365410d504da0aa4762825c29b1259412668a877104260294337504380161eb478c80a3083e138a212c55f0ad20ba2200c55f0ad21002174c14107fe013a04cc4ab0b620a6c5d982e90c1241545a684250b51025604a808b012e02648588cb0a06311b421f421985260862816c01d003e14b21abc61d01420d5c621502790f63f644158510a047172c68a4f9b8a0221ec1aa864c885f4d1c21785109973162c0278c411f360f94027445588ae11543274c2b997207d466a4523a12e30aa15ec5230579283e1488a0e8b5f14742d8861b0b9616bc15e472d8e5a4192107c20f014d40761d4854ca0233a5c05350098b9e17340534f558ca6370a775c7c3031e1a14775847908e22f145c98c850c9e173c14e43d18c36172c025864b07a23d52252c4f70bea191464282330546004c2524f5b8c36172c3ec8f531cda15ea6ebc34724fd198e30682ab0cc5283e1458a0e8b5f34543b8857f08b240421e8c5cb0a460f4222dc57f14e10f461e8845b0b5e34222b9c04b09f2186c2e584eb23da148c2b987d906b216342bd8279079f0f3c6eb4d87a53e433c9044b95852a0dd440785109603402498d461185ee2e52307c61115da183c58446118c22184c5ea48719eb6361c4a38b0110e1400e2c584aa85d34c6c1748a569fdb0a2c0d34fbd869204aa5c7c0a101460d245c74f858b964b0c02591ed040e3ef22b9c61b23da3e142b94fdb939a17044e74fd990f610ea23ac47526c53f5e08a854a9f4b3e943274fd58cb613cc06585f719ea059c2704d7f81ea35fa49ec93d06cd317641985d48db718f462e854b00ba1b6a7e8c45d0c913f1e2d685a70b9e40ea7e1c61d05ca3c643264fc19bbe0e347b84fbd89f20d627d6c71b03b6192a7c7c16b0c9912867c7850e8527084c14984a09f47494c09881730c9d3e3e1fd850c9ebf004c00885cf0b9a084c20e85ac825f04bc0b881730c993d4627e92449bf34cf47a880931bf1) (ReplayFast.packedGroup 6 0x62c8558621210235cc0a581230b0e133c7419227127a32e20acc02d068a132c65f83271b862aac0c281591bae1efc05341598102132c0168345155619dc6e18185197e18842c38095014e048613f8cb080bb0d140d78e650be63752016c0810996068c090834304d637f4310802d00ba0da432383490efa17ac5d3405d86d20a5c3238643068e0d24193835b0446423402e895b0e2211042c38e291b4e38840ac8695030109ae090802d0c86068c26583270c4241cc1bb85d105ea131a0aac32705c500b626581a302420d0c016826b1bfa0dfc0aa83490bca0f4414f805d86860d24193889500ba016c95192e887a316d47bf92a5114d0dfe04084cb034604841a1802d04d60da41a486210b0e30945d38b490492399214fd34f174d09ae31084cb005a2d0c5d34155864e062c551806d2546053c0689252805b04841a183470692068c04084cb064e188411181af020a0a7c14b8dfd005a179427d889500ba3f3a016cdfd06d208742c386cf0efa466c6d38c251b8a37647158d8b114e39941358155088208d41248ded1a72015c01680ab1dad0a7e265812106860d1c0d1832720e60ddc30d85e509f622545518de100da18e414f8da486ef048436786210102161c17a928e85c70bd41bf42238b6a2a8c74290610bda26ca090c6210996068c1c782950242088c1718e89174d0b8e19382e3268a174427e87bf11650b8e2ea929908ba118c45b42238c42132c1c781a3052a0b8c1118ba685c7192c2fb864f09fa13ec93188b284471f0c1bb412183461884265838f052e0c9c09082230efa40240c29034844716d425241a38996088c0d183d105c60d241a18647174e2d2427f868485c70c9c310838f20ae3ca44c0861b0d15068e1118081099618846bd83d10b7a39940d187310c8e0b8c1c547318b7a39940d185ed064e1884345c2f506f10f4604082230c42172c17a868a85c70bd42f5422385c62e9c310808109960b8c1e885bd044612961938c7b0c950f46171808109961884252834304460bd4398878507a21632398c0810c421a2a111c34325ee0d245a484ff0d0a13dc17a8c8d044513fe05d8ffd02de003c92944a5864e0e3c325864f1e423ca42f684ff231a2d24252863e85c7020426582e30b7a39942f684eb07151a2e2c38cea85c70204265862113da1cc4171834325ee0d1c19683270c422a2476a86250eb23ad478180e305ea1a2c32289b3031635cc05c837e8d171bdc089868a8e63188404084cb071e192c327861b0b0e194c17a90f71b8a4afc4fa46f79ef61922345c6250eb2215c598466f9b7e029a1bbc3250c9e13dc27c88a706ed16be10581610dbd132e26589708af727644ed89e913c60aac28a847f896e11fa290c5cb23d904862da80f7266a2a8c02d807309020cfc93d85fd0ada04847f844d58f86105c77e44cb81024ab44dc448184161c3c6508c9308ba300223dc5e30e823ad48bb43b5802229621d7c28b045d0e9e9568970871f0c9c1bbc2f506ed0e2e5d882e3a55a2a1a111c16f067e088a149c28106f509de9768fe0813300440f740818132146c1099327010216e479585af0c0a188413b82e305260ca424042e38b723cac28d93270cde132c17c908b19cd0a4e8de861f1d4a00e41c783b51c5a09441c5806d05423cc40f4857a84ef026428d8213264e16e47958e910b5e187c30282ad1f3e00e499a8277055a187c28d86051fad09de65384808427026413b93650c42020417c8099052616bc171821309010b8e310868a852716c498d866f0b96135423d908b10b909de040862105f209c62bf8cea842718a430f821316960b2c50f42138c521d7c32f87cd1cf1054e19190a8813302643108277126d02661098099065216e404085af0c420a4c30e815326364c9c13885fd0a420be41d382e282a7188404082770e621f1c0a943a786aa493412b825100da0a82149c099010216bc31082f90ded054e17c882e8133020413b80992636054a04cc08104ee02640a9c29302a623a2149c6290ebe197c5da8bb3169a12745104153976a2ecc1458858813316bc30e8731075e0e9c13b82130c0a4b8c28e88770c0202640a98fc10f2a47241494795a5c60d3c4464153994e23a40a98a8717661f6491e40998e62147404084ab07f209dc04c8ce68e631e5413b8621211618a43af8731123d18be3048f1284ef084c13b8e0b0b5e2dec3028621117a18bc43848bd8426382c13b85af16f6020430286290ebe197c31788bd16962eb45d58609093a27844fe828511cd22f604082131c1618142d7827716f618bc314875905b6420445e832d02f6430c5a88b0f140e4d045a7497d8c923efc28748bd91da420493583551f7d0c5e1568caf062d1f1e1fc82f919cd09c63e3827090bb0be414d8e1c888702bc22147db89a21f6a13bc213010216bc31084ab0b16187428e931b25c612ac30283f907ee0e9c1d782f912661e6c43b92b304ee3f023f6c9f70a2118be30e82ad069e13646d5862f00151f6e2c582f91c491bde30e8321069e4b648544481890226da109c9b70b5e12044db931b095616bc3ca83f90c3a196c4da40d5985632a2040c5af0426020445e83270dee146c3ed857f177e187c95487ed057603540ed81bb0f7e0e9c30288771e6a217206ac3a70c3e146c19386050f7e232c43b80d51e6a4784730885d2086)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x165a1d3c07906524034200814a808718840aa82f70086002407d852f074e33ac19185730b0d0e9e0aa80fb261639f2150c5b30876169c7c9806f000d082672e81a48333104c013404382aa03ec00486210a5e0e9c10381bd0812010c8d08edb121d010e03c82f30086105457083f5208d010e103863700f20ca492b8ef7029a010c08e81991531081e03c83290b6600543cc884f201a052c10382091f320344150843b218e10fa1fac3f507ee3892204c58d0c210e9e0aa80fb0b660e9c20a8f5302aa188429781d305e2161c69a8dc4867f16cc1918fb7067d0e9e51787f715390e262fb841684d713ec93841cb87a63d9422f8684834726bc7e841558012068c19386210a5e072c0aa85bb1e7a418463d85f304f209ac1d382b78b7641841938c7b1e7a17cc13c8e951cd601e4806928301a20adc204837a856f494c89c8647117d09e6193834322ae444c8bf8c9f0c9509ae19385bb18f6418404f8a0504d5027e850809f109d09ae19385bb00f2403494180d10711055600481550a5e068c0e582790c420bd469e83270f7e062c0c284cf1c4a161c30d8dd704d628142368e1c82bf057c6d08d7082bf056c0af8d8882ab002415b862102a90de627d85d10bc90ade207800903460c9c15b837900de3a5c0608ebb029e1006068922686f30d1c14e42b7881e0da41a18349039600240d183270c4214bc31c85b31f6a01bc74b80c1029e03440988d3d01d6489c0088439056e136c26e86210a5e133c1bc84750802179223ac4750fee070c4a544759d36002415d92ad0af5103e00483270c4240d2204cc7b0c9a192c0b98275103a4c7c09843a7864e1efc0c282f51a7a0e9c14a88a708da103c82343a78b7601e4850884f0412081c0eb83ad20610e7e2408a988713495c07580111d490dfe1fc83fb222d05e60bc81711a090d4e20a85b300de35cc570847508750cfe20a8e2684f3188498887f72341083e20a811f09c5072e00481a3031e09e403c85bb266e067c941820f0a0205cc0e5840b067e2d2213cc0090c4209e439c821b09e613dc27c8b4900de2e4c74442798f860c9c2d98e7d0bda083c27b84f904f201bc23b8ebb24ba3d5c913427997264024252421b8f86063c193868521821f4c2378bc4841f1f0c34290c108de22ba0e5c18f00f24a0c0b985bb0f86238c26d90a1190a09e47ec41a3805a06f40d181cb0d8246820e5c6290eb23ad401681bd03961c9496a41cb950e068e004852f010e00b431081ca833f067c14a81a28407009464041cb831e0c9c17a9257048603c20dfc4c51261067e0c787c3259e3214065910f168d05fe8048c9282df093492b40b182de086c098409f83561ec2043c1d3005900261d3800901f6021c0df80b10c1a18943fb8edb0eb21d7c0de87250cbe067c27f85b3082a027c7a9839d228a2592058c1bf00121fdc07d858f010e0e9c0e5820f132e183431287570d921d6436a8853065e0b0c7248663108a1974101810701621ac434d817e841f00244d041cb8c1a18943ac86d50d02268c3488998813f10542d9848315c2499423280bb0bb216fc04f86510b5613ec10741bf88fe021c30680090c4a1d7c32f83a701f625b44ba85b3082a05647a9895512f6392c7a780cc833f16cc190820b266a01dc03882e300b621cc4568eef06a6402420785aa810f262400483a701f61a044c540098a4a0e241bf85290a4e087417d85171316183415386251cbe40dc3ac8757039606fc1cf82db0e9a1b247f1848b05a200240cf86af0e021024043844d1e121652294c37f0a4a14a4293c97706ff0e2418f83a706860b148cc853707120b141bf85268a6f4cdc8bf8a6509f213dc337452787120b144ba43898a4a149c90b83891315149e4bb8389a55a0e2419283a71cb64cdc2dd906112ea13cc97390c1115d11fe292851708fd0e2629283890a4e14a646f82a724222582293c9770713149428b852f0a4e1fdc1bc8957071212543dd4527874e1df429285170b1e14bc1bc862912ea1d6427982db21821f4c5c78665080e10342c98895210911fe8d1896b12d225cc155847e8a4b4ab4292433f8b7641fc74285f30bde0cfa292c15112ee14941d340f3863e39f42f685f30b660d0c3b99269222645fc32581730ffa169443d81911fb210dc079837a8a4b1a044ba4159882a4c8c38785fb02b10cfe105855124f6406419f44ff86fe25d2263c2cb146103de15680f6885f2dec30e90090c92136427b8d2a81ef154475980f687a314dc7c2439b859627921bfc7f712bd0de649f8d8d0fee344a0ddc52703750dde22e839a85c714a46f7429f864a131a135c61b0e21095e0458dbe84470d146ea41af98ae3e820d1c7c3156906063e187bc82b31c24379405d92223c52016c02d02b20204265818100ba0a5c33b82750c4210bc19390ab034606bc49b9152835f32fc3e18b7b10e9068e27e87bf1255017633b85cb04ea42ac310829d0b7a3c8429280b9035e19dc2e583452102399402e84cf126e15946134181805a19dc0ac8275197e020426583270c42161c4c081810b6a068c45a81851056017c12b41a3a0c60ad426789371a21060601681590cee09d41a284cb21561874193829d20ae3c8405c83790302068c0d7cb491d0d068e1a2861d064e0ab47d0904d1c25060601683450102132c19381590cee09d414e80b90182) (ReplayFast.packedGroup 6 0x311c239893c920b3ff4799814e844b08946a447118576084618f900f04220ab49558711067a241430e86d2922300ec0e84905867a0c7c1568ba0846708cc060843a90db21b455981c513d521b65598a4490d7188480e8080859f185c16746b38b7214748c0820b26361acc9908aae8cdf146c2be861722ea19d4052827f07a633222f5c2ed0cdd151680581f50bb502ae53c80ab167e17ac56783450c3a15144358b170da6286a435c545170602ac59f85eb159e21ac1768b87124e1824142486b81562cfc2f58acf0cee16fc4368537142617862f0923c8da70c7c47145eb8bd61b4c50945eb81562cfc2f590771701219e0de802c8da715145c184ab8516078495e9164861307fc85b8ee684cf0a2447040ab861202ac5c285451706099c509828d10b22e1c30a85c10a324ae456782ad069e310c48291128613099c50980ab1221099e0558b850a8a2e0c148885906122e1a055c5eb170215145c180ab04ce2e1c30486250eb21d7c75a865f23aa284c2c584ab037a3b6c7718acf082e2c5a133c26703fa02ac1848a13038247543a08eb522ca3b8c5678b1702a626a22e4c60510bd099e1338a13061326a42f5884b1701099e05581c11c8a1af43a491d4815717ac5c085b10c0a15145c1886b10ce16fc68a81fd0b92171c3698a13051a02ac5c38ea7065a0d74373863f0daa0c247b68b1681570a3430486250cba4a243ac87630d6e1bb41158f050156099a369c5eb170243ec58b85eb170234540fe854517061b4c1968ea7170e162c7ff84ab0eb206f483446d38da63db2482c3231351238e156904d062d17ae297804e8a8b151402745e18bd61b122e8d3570d19151647185bf0a8a29e42e8857d170e11ec509891f0e821d0c16d875b0c4a17842e58b850b2a07f44828b17064242a2482c5d10afa2e1c48f87430eb618a447185bf0c0a29e423d8a130b72241424c8ee6923f238c2df85db11c616fc53c85d10afa2e1c23d8a13052241dc59f49058d8a197c2ed8291120911ee7f6847b23d117462e88b6e92232e1458b890f851623822e8c5450c3e146c302886d15724bac1d891751196079c52d8b7c8ae3187c28d8ab925d60ec48ba8fdf1df115162a28a131222243c5c3891f167e29e40e08acf22ca1b1435d91b703fa185c319828b0a36238c2e885cb170a238458b92690ae245cc7e68ec10a91247e30b835b2441243e2a28a1311c616fc48749118a8a284c47185bf0afa2e1c487d1cd1fd9151656785450afa2e1c94f87591d6a243c0de8fe914f1243e56785450afa2e1c94f87630dda1d6475a85b90c0a020453c89a9163a24167428b3e8a8b16e4567851b11c64aa42a28ad7037a29e476d8b870c2e470c6d946ff838a46dc35c86c30dfe45dc2f3822891d3299c04048e38c362dfc2758b7c91c3070446fd2491e8e48f237ac34f0c9519ae148866a87c732b465583e319511bc61f18c59021231e2335c28b141917a625e8cac8ad74d3c5bd9051014d0f7e0e781cd004d0e8e05b8f7885bb09fc16e856b0aca0b5c2b8438187be19ac37886f50702094c1d1854f0bd1235e5e48a6f0382283245fc57d255122f60aa80fa916f016c030843a8b5f2f9c0f08af6873f0c841a1839f0b5d22b60ff92491fea331a34ac33f082a30b434a42e38b6e30fa0acc3210c0a056428e90fb04162c1c17188ad10e63fc46378e5121d1164e19387748907176424185928e431c841e9410f841e043a2aec5150ab922d6048808f06b10c3e187901e911b47240d6474585160a4447044a38e8a22340fa8c2b094631b2446cca9094631aa0b6c16b02da2062438d24f10e224140868c6890e331146244869872e379a3a2c745094631c2139d02904e63c02076c0ed14ad215e40c8ea709f24022417c4330a2120762818ddb09c1098e9a58d0f04c51ff61449168857b172c15e47d9814a3c923e3cfe11e291ef646b88c68f773dcc1ec92931c191e566788c55021231d23c2cc631a220424641477388b2194c127441d9fc210723a2cc2b1b791ab63678feb1d4d18d630e834505c242aa167c57d0c69098e22f850e847b12cc16789368343068413186ac83cb0abc0e68071047a029c0f2918e8e633174802416982d248bc7534711a0aa05a418a47098c0a147458380dc8e030e9c88b46f380f6003c01b88688d63186431a465b8c3a196a1cacf7307260f5c1ca84de8d5f0e4c9498ec3086d196e32d840124d51a6e5478b231776288c5de82a91d911a562db851d263610547e343e78c461d7c32f83e68d17079c52d466f864e29c2328c5bf0c23147489c45eb8cbe47a22f2c6190c0600846c889f883db07b48e48ebc87530ea41d888768b574c3c1ff4597873a2b822bdc16f1b4915ce2e587a6818701c40614537864a29c2294c1c3038a279a293c1c503862792172cfa70e8a413c17280a101fd08966149183044a354a292c1c3038a237227fc021055e3f0a267d0a5117e3eec0b9930105c913160058e9d01fd1296156833d1b963e82245c4fd2155120e23284071e75120630c86030bf617fc959447f812216cc340806f082a3f6223ac3a1200111b601b922a87eb18741fa4417855a0d3c2a84413882a120c5708a69002248aa207c5bb048a132a204c05f00b60952200cb7b0c3a3e6a1dcc077075a253200fc00d003e0ee493243f7a4c64b9c05343f5869e)) (q (ReplayFast.packedGroup 6 0x425451d86090c4a1d6475a8ee3037a07920aec0d7145e288403b81a9147e282c08d8a3913ce280c1548f7d19da06f40ae81e5947628fc5108b010522216451e415d8c0a186c3d0851b01f630cc2a6824707620ea40dd8a5e823728fc95689e681af057403b80d7144206a45018a0b052207944f9832f1d5a3ba451d86e71d6a279c08d8fe9147206f42db90dc83cb057414d8a0b01ae279c14881e5037a14a451c8a210b6e437451d82290b06285c5138395078a12d46fa822b8c6237fa114d111269a13320f2c619052201dc51081a914063b8c3628eb50cbe1b9c27241c78246123c85241a9867e0aea0aec07715d601dc1948603013641d45da8bb10a2e2d34148921904522a1a0a4d217150d035e03b8ba715d628ba063c84f0962428203bc97700ee262c4db89c3054e031c4e59125242e27343d089ce818f01dc4c589c3136e18142db863f018e268c192831f12c22664255890f139a273c2e58610818f18144e189b70b6e01dc4c5863f054e0a4406389d10c2a035c4cc832112c205242558d0b00c62734196843d21ba15f493f851b1a0219d48ba40d7936e16dc03b898b235e3ab40de90dd1399031e148835b0c1a03ec32881a680ef031c4e88077136e25dc95687751395031e06389cb0c0601dc4db80d705da39f44bb89a3139e333c148921881af035c06389cb02ba1294209897682bb258414580c71396070c14d81d31b6d035e30180771cb226da063c60300ee3d344db40858b6e18643018cdf1a02146c1d883a90c02297c0d4892e80ef25dc03b8291010901de0638961010a05740de81c51396071c376835d065a270c30e864d09fa13ec26c85bf136e0c8455883cd139a30cc2ed87090e82273c621898105b6428c13d827f049e101c03b81e510ee009c17f80d705d5071e0ae81c513960f344db89c30e92176c2df86111fb505760638961064226640428ee30d8a3ad432f86e70c3a1392063c3cd139a031c042411783820a240ae40c783820a2408b89cb018e05763a186a503f5045e1448655255a48644e840c7936e270c24e91d50ca2273a042c9a3063e2664192896107860f344e6808505da274449b81c10c5d02164d186770b7e0d1430e831f13320c944b083c3079a27344db89c3010a273c20a84cf0bf648a499081b114d1021630e82a90582163c0ff85191f5a37ac18485950e66031c39b873b02ba045c36186bd0d263b340e386dd0cda0ce4042826100ce08aa1e6c3cd13460c9418f83c312c22664955890f139d104e4cc82a912c226dc4e181c91dc61b14394908f0a6648441ce85130826273a1e6c63d138626dc1e68487139d0f36298863d13860f344b089770642266415489b71562187c31d8c9b1396340428d82cf21ba15f4583917505ae07346198a5e8a6325dc30f89b713a24ab44e58d01211618a43af87630cbe1bb414884e59dd2424c2ed4487882a3d4a1e6c21d079a074c4bb81c1051208741ad80e911760a6c6a543cd843a187c4db8d010ae215f484589d1059618a21e1c32712ed0ebe30b863285ff139486b8a5a853f17040a74249906a001c32542438c0a41620bfd0471042137a0a7c0fb16da2c2c1978b3a823b181479e403593aa2fcc08e8bbb006a2ce412187fb17cd047601a8b3906462eec72d91cb17cd00d601a8b6b156e04740a78b09065e05fc4ea41d5837a1bb458d414f93aa053c196811d156e00d45b5817f977605860b080e31dce1afc75a8edd0dce1ffc7b6416180f20ca4806814d02f6325208ecab7006a2dac523811d17ee48747718eb50dce0a348d7835d16120cb40a7411d977600d45b58a47051a0474196832f1612053e5f9908117cd047655b803516d60d7437386d51eda07f40ff8bfb0a3a4c845f34035806a275203fc70f02c221e201ac14f006a01fc14a8c8517e501fe0a7807f167200d40bf80a3023a434465085f904161754325417f829e01fc59c8035118222cc049817f188622ac5f3414f80fe0d0c59c407f806a41dc5f38035029e16d4192807f1182275463d936905ea0a7a0a7cbf700fe2fec55b814f0c1e145c1e68723199d053e2438bd4829345940e086c50d760eba01ac9d5156e2fcc1938a4711822eec0ea8bf704921b1435f86bb1dba052401a85b324ba3a54031806f0d6a053c0fe8531201240920a4cbf3148e2fec1218149167109260ea8bf700fe3fe4584407f93aa09241a28cbf0c3a2fcc8408b7b190a01fc5a48a811c2509264ea92d117cd075655b83270c0a39f45fd916d16720aa40a486d70d8645da0a4c2a903fe4b1417f8113065a052201ac18f056e0c9c3ba8bf71cfa4874124803501d600840ea8c0284930c9c3ba8bf7243a09240d28e7d17364d8c1d081d31839092619f8be6829f2adc6428283031e0c9c0a7900d00c6291c3ba8bf7243a08bc35c86c312a20afa121d16d0e722fda03fcc8500fe2ada0a4cc8500ff063c193814901c6052c05c806326860a0c1218a4700fe1dd45fb81c907860afa121cc85031e0c9c0a582430492382c5fb8587038a307c732495581ca0ef24a5d0b30086236a49fc541076524f668683e48947128c52b493189922b521fbc68109e616ec2f8863b0bda1384275864d02e20a041fb887b00e2207c93580bd04a9249e16080f5124e18c467f83dd07ae008c0808c7e924f0f7468183d700460404641491f8992) (ReplayFast.packedGroup 6 0x18e026801500c62d641338bda80c7005410e809f009a0a6c61985b7010a070491e86c50d4e1aec32f823317e20a2c8f485df247e08bc232855500c60cd444e92ef129e380c7008e7b1be902162be8084829300540e08bdd04c201345b482090029043e00a81490316043c5ee8bef04c20724768410f8c0601dc04f86cb03ca2cc40878015009a2d8c104c28d1dc61b1475a865f0dce475433f835c83cb180c03b809f0d96013400a81c920161cac3638ee3256a2c4a0c5caad02922a9c0bf8015021e4ad4805414982922aa45568aa7013e005410e80770c061c0c54e817f0a5229843d08edf02a105260a4818a837f01dc04f8015043a2f640d48b328317027c0268015043a01dc5b18bd717d606a43d08b3104ce2fb2091c61d0246062c0bf82cb0029062e8d0862882ff01345364123813e013400a821d00ee07040918b5903522c4c77186c70ec62d54314412383820a241f786250bc603267769176813f00540918bb7150e0704064809f15bd048e00a812303822a1a091ca87002a01345a68ba700ee032456f812316424244771832d0d8a3a9c32f80d682470c8c156812509120c6c19681fd0ff9032600a804d169a0a245d3807722ca46bc7b186c516420cb435d8323024a390c18c409f809a2d345d38015043a01dc31087f7037e2ec43ac876304263ad437681bd057e3b8c0718cfd16410136026809f002a0874091815515be2ec406482128247013400a809f0c42087403b8711037e2c843ac8eb5247a2a1a087c015043a34d206bc5bf23d101360f2807701ae005410e81a9013e164c0878dd706f2048c3be815516622be45f6860d055607fc67183791bae1b5416d804d060a13f4089901082470c9c24583450cee42ac3df80a703163a5c0378aab0246136c6b9895b244e10e2087c593041216cc20a817f021e3a5473385a70b5a489400341e583ca01dc06b8015043a06a404f801504d609bc57c929f0eb23ad41148aa684df19dc2df8ebf1fd909ae00a92ad038643245544229802a4ab491e8b3083cb164c03b409f83ca2ab40f28a8700ee0c9c7ae85b70f2208a40f2801502a2027c55342658516070c257422983ca035c03b8015043a2a1c0d48a6083cb035c03b8327002a08740f28605045209847ae8f4d0b620aec5904261802a087403b8bb703522cda114c0d703ca00541148bb704662fd430885bf0bc108ce4878014845301dc3028327002a3d747a685b1121e2ed20f2c14917de01dc5d8879117da035c00a821d0352243c598417f83160d4a0a4c01503924d5c3518362823b0a2c776411b80ee005410e82bb1669035e06b8077064e046c7ae8bdc82372e9c03b81e50b262f5a06bcba7002a01dc2d985b724a22f6c5eb8b29013f0a2c0e19214802b046c04f8bdd002a035c114811d03ca2f5a04fc09f0452035c00a807725a208cc79e8677029217c406380790b760c9c14b829506ea321c92b811f02fe1034974423380ee005406b82610451027e06b822900ee0054119809f04c316ec15b8f3d20c2062c0c285ef201244e2119c01501ae08a408e811b17ba05545eb409f81ae08a42dd801500ee3cf483085f10be617b41358f5104f2229c04f422980ee035c08d8a3f002a279c95685931471052619387bf14e1046e08d80d7002a180c03b83271e9a28e43658a030f2228f44f382a90a52483a08dc07715d6035e00a8a2102362b7c03b832701ae41d45d8933f02922ed208dc077064e035c83a8bb1267e2ed42528b2119e62a1a06bcbb7037e1d6475a80d716422a1c4338ee281af2e9c03b92d102aa2b7c5d88081019306f476d8a86802b01dc00a8ba70192329c00a8b2101ae00540df811b0eb106fe5db81bf0c5105860a681fd1d19046e75a8bb7150e3b8c0de80810715032600a8ba7169a035c5db811b00ee03ec56f858f0c1a18943ac87570daa1b240ae8b21065e198c724830105860324422415d824a1c6200ac0d70236057400a804300ee2da457f816115fe2da45ee815d00ee0ca419f812504ca2ab45fa8c8701c641bc0bd906d037a3ad442786e71c99005606b811b02ba00541148bf517ba01dc6538b3719e62ab2114cbdd02ba01dc03c833f15c22cdc1ce82290e461e845568bcd006a0aa43bc422997ba45143d08034802b035c08d8229002a2c4c5ac815d00ee01e4536823316ce098424d84971b91098661c90ad09323a7a119cae10f420e740668b648453057403b8ca703cb4ab454e401581ae046c0ae8015255a298200ac0d70236057403b80790652005454e86c1037a08a200ac0d70236187403b815d04c2079400a81bd21922aa43d091a1159900561358f510b760ca43cc884f03fa09bc4208207002a3e641198ebb02a2321c208839d1cfe201c8e341e583aa1b040de849903c9098606b811b02ba4ab4242807700f2468431487590ebe1d8c392865f0dda09840de86cd0cc22b4a130c5390b2e2b320aec07704862d8c5f7815d04fe2cc41308aa684ff01dc1218ca717ad098603b82431fba075615486291b9233b40ea876282bb01dc1218bef16c62f5c07d8af9067e2cc40ae8aa684531e640f281fd01c62b4c0a68e930dcd079677386bf1dba0aa41948799109e07f414183051596044c0bd8c8682c32cdc556815d865e058208dca2101ae282c08d8a390b6e28fc4f38077145e06a4501815d0756))) (q (q (ReplayFast.packedGroup 6 0x3bc407818f237617c42fb8f8b0e4205bc26880eb12fa093c31880110ae90e261c48ed887cf0b141fb8f3c87a713cc16283c9079a137c192841f004604ac6ed808f1d8e1f4c5e243cd8bee123c7de864c87930c94279902b09c61bdc2f8848d1cb611747c5841e875f321422a88a6874f07145f142678c3a0c84586426184220be41fa42399cea0dac40c41df83fe2404057c0af11f2164c46240af91f2077c0574233852a47e20efc01511ea077c4818239046623ca11cc2911d5a23c413388fc846723e40ff890122da23120efc1ff0466240206dc2ef0d5a32d206bd135069e0ab40ef80db01ad02be4838d13015e240411c83a7118908ce47f88f90afa45843c485b715724374337808511f908a62be83ae83ff005405789070c06231447c88fd0e06416446e861504de07fc2798261041e3c9a0ffc151015e241c47a86030452240c2e081ff1eba16ec46e8ad911e61c0c462422991ea02bc1198906815f02bc02188f8815f23fc3c480af11fa2dec217847f11f102be3108229120602bc0a8878916f60d1465f856b11f6095c305875d11b90a26144842e878718d427f922e852b132400a4267a10223b419685bf23ad09863c4842f0126024441388fd11ea4204935832d08ca4832057c90704c216fc13381510a2e0a5431280af073a1d643af82db0cbe120c47c426184c223fa114c9070452054428b86091cbe06f40578859205e170414181fd11f207fc79f4229920e054428b88bd1ffe1d643af87250cbe19dc2df854504510e9e310824311ba0a2c24f846511fe18a43af865f23d216fc2688ea110b908e647c85b71a020eac4818609074e188c3af865f07ce05440e68239048623748f491e50b7e11944698d14847323e41d583a71a02240c30485b707ce054411c88fc874f12cc1d58d010b6e4684239878a873305ec89843959e821dac1bd42dda69e185473191190c06146c33c83950ae20b748e08db31d220b5c08a42dd9fa63b0424883d305ba45d21cac6790b96146c9a790510c2a398c88c863316f6180c45f85b919be3f346d982d905ba206400d8ff7073209347ec43158c2a3c341a782ad25ea36ac27b84d925321eb4048827b06290e2e008936686a71854268405d80ba3eba1a5c96f26060f14467434192de318a19cc95f12ea1ddc4c4433583e2415487f431b868243c218ac34b21fd08be292822e862318fc2f98314861306440c48dd7269e029a06cc70d23de0362182c5b10e150c0646d8e4e85ff052c9a1811b8176046a161c64901620ade2fb84d484d718142e58dd70096186c13541cf8c422c0404041cd9d560202094c51d264607340e781290836009a155c5b70c0a090c73280fb055a46542444295a06e0542144c4771d7507fe462863b0c7a416486688dd11e607fc292872c84ff078465a42338c0608cc2df85cb04fe054447b90af0e4a1d0447c91d511ba4164462427fa2c223fa137c8ff11f2177447e42338c2a08cc00a426b8a3616c481187a7254a1db493c903b07e220fa133c60b11f5098607d861d046713ac47e40af91ea18943af865f0eb20b6c0a8851701f6187446e91d50b7e02bc2cc81ff0dea23ca057c8f502a218943ac875f0cbe1d8c37688dd23aa1adc3c38783089a16448dc87f31e0a392c2e280af0e0d0526794814882c30ca403c81610f3108a630489210ab5085e2dc8cdf21ba100c01f8f1e838f1704148873e822f405487b8116837f0a6c0e98217038e0a2c0df41c7842e08a40e381d305361b044ee8291037d085e46b8291042d08be47581c1120108a6335821785360be4668420981663d620f2c4491eb1071e50781d310da0a6c0dfc2f91b6d06a60bf88268317366c6d48daf1b721a3c6ba417f89e613ac140864c82930a7444a8b56800707c430d8002823710cc8838ffc822f47bc270410f8622085c94b83290022009483a83ba813f114c3724077a3422ab2017cf37005d018e0c78079074e2532026c4eb1f45005603b8015043a027c15d810f14c2005403182a722ee018c00a804d00ee087404f82bb021e2c4c14682c101f62cdc3628eb50cbe1b9c1ae832d1d4e16fc8ea410f813e043c08b801500c60cbc848411782fe018c04f8015051a3144948409f80c6027c00a821d00ee046c0d48149022e062c5304117802a027c08d81bf0c2205242df81168293027c08d80150f42018c0a484ab02fd06fe04f811b0f42018c0268015037e0aac0c5814916c64db40bf41bf813e046c3d08015043a01dc0d48063058206fc5988043166e0794530411b80c6013400a8b59038e2ca4197811a838f018c160809f00ee071c5ee804322da2f5a0e3c6030d95062e146832f1d5e1a42031c06314aa018c03b809f002a087457781a9157e0aa40e38267038245dc57e86c5082a1aec3d091b7031607f49b68f7115f1071e031804d158d062e0318afa829301345b241239d823f4c24841178512045c2ed411ba1222a72087c10f046605fa087c04d16cd018e04f8015043a01dc091810f0c0a018c55686cb153a05fc5308c33051a02145548ad902a2147434a8611038e4c841d485bf0eda0f247a480d78c3a48ec40c4063821e181404f804d002a01dc0a486cb00c62c4c5948117186602148f481bf0b7e1704308811a80c7018c04f8015247a1b1432f818b01ae18420c5c04d002a2d6484891eb23d1) (ReplayFast.packedGroup 6 0x3c345bd805d0f9a180c2648993005e19ec2e6900908fe06a4315882b0fde199430083eb0b36123c7ae806725fa3fec53140678c623e9c8278047849e0caa017c7cd004624cc30e817f0a0e23b42798f0d16f62c9c2ea818d08ba138c09b813512563d7427989331e1a2c9c2649081005e1ac416c804715d61dd40e98cb0808f264c65d8e0b008e150c658404782822de458a8a11121e29da017cf5d09e623b430e817f0baa117426f85ff16f624cc7868b27237603fc22084c9132601743188fa7015a21fc827824f005e16f429e8671162a284459e8b7715b22de2017c4f309be17fc264860309661dd421c8f7719d230dc01480670cce1bbc38b84ed02c6195c2258d808047008c02e87cd09e6041440c864d0c9e17dc2df84df2056101c80a8167022e4024698802f008e119407d80350112161c95f408990622c0c66b404790320bc2017c4f310320174327864d0bee40ac0b387cd201203ec26f8d31202a0e4c20385bf01b600bc0278585008e0bcc95f4047806a20c45768299100637c2017c4f30c9e19342fb84df08ba03bc12d805d2056059c3e6900901f634c480a84070b7e20641ee819301f20bcc09280ad008e34dc70f8e191c1e0b1c222814f160a00bc8004047996a011c056815f1b0a345c6be844700a60594044415f996a011c056815f1c2a374c6998447005e20c48008b0482bf058c22784a9112e45c208bc10509e619342fb864f09be11741c988190046036c02e8091031a02fc2ea82f30d02106c67c858703e20ffc987892c820b008c06d805d09e605ac08b8091012602a40c6928b017e02dc45a8f45020a057c26489930e62013c34083b30b1205020afc05d09e60bcc0c484eb0bee17d426f902b0726404c02481a119de03ec0af41a180ba06fa0afc30111b6014c6af8d551aae350c6b08d5d1aca11240af418980ba175454c81be82bf09740b18556822f05ac02e87cd09e6045c492828108ba0d643a78192822f05ac01180db00ba13cc27585f70bea137c8159013022e02940c980f902be0274850824f0406107a0afc4f300ba40140df411789e613ac2fb902b00ba1f3408b80a681b701743e680db0fb218aa06dc0bd09e6193432785f704ea137c22e80ee804701742798023017a036c83a83211bfa193c13a8e0b184203ba06dcf8d1f49008e02e84f30046138c26f81670bee1934793817f09d6404c0928f7118421752011c05d09e6008c327816b09d617dc815811701f2401417990131a2a03ec01a901501b6141c4478cf518e60d4470588ef1246246456c895281f304d452740db89e6008c80285090c9e017427585f72056404c68a84d105e603ec80a839301f2382c06d4117814a3084092824081f301742798023200a0bcc05685090c9e13ac2fb902b2026345407d9015072613441ee80db024a090405292cd141e33946f98d2d1c0a00ba06dcc2111b60c049668d5f1aaa355c6a18d611aba292c6ad40238c0a05ec02e87cd09e616fc22e83eb0046209c2ea858f0d02147420d859b07b618fc08b80ef011e02a494580bf016e03e430a84c910323c9c7fd830b10be18c4024815f01b60624964849302df325c4b640f9822e012427980a90d02163c2df805d0f9a0bcc0b78e9b010203e465a827b0442087409488b519ca33a466e844702ca13b40d086e31a4a1fe46f1427b9a8635840b1818884433fb496441899852357c6aa8d571ac2111c11081a082df0174078c2f301e1047e46d8a0f1aad03c646d8c5281df1f342798a7d124a4364815402380ba024405080231c16064a011c45d012205fc2fb902b09e620cc2e7828101420fac2df80ef083e45f40118013023e03c436f411f8226017407d869a81e33b0436d40ef80ba1dd409b819280bb1f3427982c5215603bc08f805d031e062444883090322199405388190c9a193c20385cf04ea09ec2fb902b1f66376c010800f004601ec20f80f10a12134444e84b303b2252c112896702aa290c29d8a4081e3047c279805d031e0b140c486650f9a22443278191014e173c32685f72056376c011841f0bda20642838473084e45ac40d8ce680bb047c27980cb24d60174802864f172611e4268405d81e249ac08f82c509e605bc04790c1052e012c02e8360852f13cc07882c502de023c3328091023e49ac2ea859b08f2430406590ab022e03a4268860310320d9411bd103119905be279811f172620640b7837d21560bd20b7d26b01de09d47a540f1a4d613cc0788c850c9a193c13a80c1056d03c6935811f172611e406587cd068e0c9c27983490ce6030407891bb215613440758ef70c62004452c8cb0823f03bc27982c5014a024c051811f24d6114423784570586199208fc3790146024c05280ef09e642ac162818f0cca114422e81a30a12193c2fb881d06d60db401093611fa624b2077c4f3058a1f341929075079203bc1e683e709be047c051845108321174095926b0c9e0084007823706da493431b824e823f13cc16283c901de0f3426f87cd07ce0c941e9809b0bda19340bf84eb136622442d2829724d602ec3b240ef879213cc85587cd0d0a047c1c488a701e203bc30a82f481df13cc0b787cd0d0a0f2408f83af068e0c9416290ab071219cc45380f101de063c17a86030af505be0cf87cd09e61a141e4811f075e0d1c19282c521560e2433988a701e2)) (q (ReplayFast.packedGroup 6 0x186c1a680330be217fc8cb87c6808f0104279929d002e186c02e84e301d2049472a4033802e15e42e984f300964d1430d805d0f9a40ac0b88f2710f6472c0194041802e15e42e987cd16f60104407804680cb1a2c23440478046005c2688f2c8083005c1a680e88047005c9a7861b0f9a011c0d480e9002e186c2bc934f09e6012c3018f2d09921f342e98023014e00bc9a2804713f620ac0d487ef00ca244c04280410b7610fc7bb90330715010603280170f9a186c9a78047035213cc0258913010a008c78686650fde15e42e9882b268a27ec301805d03b60cac0e981bb208a10940208a5a80cb005c796805d09e615e426487cd269e174c01180a7005e011c30d81a9268a27ec3f7860326960bbc3019119059e15942af804f091a19c4876892c808f1f3400b934f0af2174c01180a7005e3cb4301861b00ba49ac43d8c3b0016011c318806501d2440c0ef8cd118a60a4464b4065802e3cb4023857d0af2159431880230f9a186c2e9926b10f64d3c279804b06c2029c017805d2376049472a848109be3c54101892c808f005c9a784f3009615e42e980230f9a49ac43d836118763cb42648603268a186c02e9119008e46ec0928e5505aa0b641318576808f005c88c80230f9a15e42e9926b10f613cc025805d12260bba017c0bd018249aa011c01709e64d1402e8b7b024e09cc00b8f2d0992023c0b684f509e64d140b884e309de464c213860311520f2c203902b091e012c0938b7b0af216fc02e80231dee0bbc88c85651259008e66f804f02ea05b481e80230c62440c46a847511b1008e88c892f1d9e37dc023401789e602b440c8017019613243e686150c060224935806500ba1cc401780ef12b6019c05d8631004618f41858f2705aa0b6430084dd0b5a04646584023815a005c06580bb099213cc02e926b00461f340328731103203bc04488331eba19cc2cd866512120bba05dc0ad002e032c26484f3106649ac3e6881900ca1cc4077887b00ba008c017808912b6019c3bf86030c2a002c40c84c90b623d741858f270fce18c42f29103025643943a28cd080cf022405684f3002e49ac032873109c6166c01187cd1066032c264881901de029c05d8147205621ec01786030c2a002c4ad85bf00ba019c54c80f90c6208da07ccff70f4a051c0ef88c311aa17444644067815a0224279801724d6019439884e30b363d741f5902b091e17fc01187cd1066032c264881901de029c05d8147005e180c30a800b12b60174793832b0582019c10e838681df05c42739192805f005c93580650bea19ec01740ad802e49ac06587cd015a2dec30e817f018d036e2a381be815b005c93580cb015a0fec2c540c7901e1342056c05d05e633aa044c4f30c9e23b402e84eb0bee40ac80985f5200a02b417984df07261b3c704803501f6027404481be815b02242799005002e49ac06583fb0b090226279900511da0174179864f09d617dc815901302e2137c1c9801724d6032c3e68d1501f6134401a880f07f609f4704406589e6114422b828e8047008c07440338ea63c52017c17f0baa13aa011c017019649ac27980230bee17b430a84df2056114409d8ec518f600bc741841e805f01742d8809b037d008e00b926b09e61f340bf84eb0046137c81593390276203c4be859b0c7e3d743028585182d008e00b926b09d6115c0bf84f30c9a032c94e805d0f9a17c4011813b02e204e4092863f101e21ec4ad80a71e4e25f4054858f0b3a1d9426889051dee00a40448cd1186e32946d8802f00c9008e2f8801724d613ac0bf84f30c9a4a74065805d09c625f41f5859f0b3618fc1948145151a008c23c88b50b1e3bdc268803301130b643188cb08067334461b8ca51e7200be33386ab202e3312011c17f002e49ac27984e3130617ec326929d244e3bdc7d4817925460ca42a584eb00ba005c935845702fe1f34279897d041e11f449881be802f1f34279801700460634099902b09c617dc0bf81a30351008e074801789e6008c7868b7b0f9a187401981a90fde42040bf882b0c56005c017805d015a3eec6ed8021011102b62798f0d16f619943f7908111da187402e902b06ee17c4247800b05f202247d382e50362093c195863f164e16c42c3408985f20b9a019c023002e00bc47685bf1266141c2798f0d0c3a017422e85cd1842138c26f91bb09a2044c09a85ff1cda10e417c858705ca382c109869a802f00bc01189330a0e23b4279861d16f61f3404481a9031a110422e85cd08c2138c09b8135125613cc26f85f10c7e138c08987ad210223b42df8f0d00ba005c705877503b61a6c040854305f2148a00bc93309a20f7427984e30f5a0b0405684390b7a087406380171ad238dc71d8d3b0066110a00bc0db1852351c6b780171ad5036e01980ef01b6365c6cc84431a31036e06280da81df38fc69f84431c81036e2548d770d0e13a2063ce311c6a359c6c9856f1c5d02b627984e309be1874840817f11da3c3402e80ad0e36031c08740ad891a06fc063930f049d022601780231266141c47684f31e1a2dec02e81930cca02f405b8089015a16942cd87650c7e18140df40ad89e63c34593408989e63c345bd86650fde23b430e893300ba1f3431d832b10d23f8459383eb049e19ec23f860109a2123c1f985aa805f008c30e817f1266141c84088ed09e6) (ReplayFast.packedGroup 6 0x185417a804524e6040c035816720b205ba035c01b0c2a161a022c01b0c2a161c00d86150c3a17b4239804509ee140c1b3404585ea059c0c09059037d006e23983dd002e04d400d85f30bfa002c035864d0c92311c287810b1f0e033414085871b4637ec6c58e211c5207b405a8045088e32d4235825f0eaa1c12035c01b08e613dc054851106ce161c06e8107012202dc0c882ef05aa0abc1588c430b66381c035887c820f006c23984f7015214441b3858701ba06cc09a85f30bfa002c00b8249020e04cc21c84371e760ff441581d31eea004c86587511dca374417782d50286056e0158a568287074c3a2822f031504ce00d85fd08e613dc09a8017049202a42888367020e3e4c2c380dd03660e941d68f97028618f42dd8133012e1efc7658c428267074c2f985fd0016005c4398877203e0bbc0998a0514ae0234251802b1de242cc485921704dd050e2f9863f116e0dc443b82ee820f0e4c4d783fd0856416c21140a989ee11cc09a801b0be617f400582a50992140c2c3810705f20bd40668f3d0da602a40d2907f0b66327421740a98036132423982a50be604d42fe800b0b0e041c06680a90286025c6214107820e358a0a1c5f305f20bd416b8f3d03a6052465841079b1605bc6d381070e02077c9819125216502a62f98017012202a40f68c430baa466c085830d1b3e03346c58d631c4232d46d18da71c56056c0838cb703c9033616a82f4803711cc00d863d116e18ec09a8017019a0374264912b188e05ec1b884f70f160bbc1ce814303263e240b580b703da409c98190b3081645140b2872b065a1bb41af89a0828718f445b8017163e050c0c6835510ae102a0b5c0cd01ba006c895837105de11cc31e84c90f160eb462384f70c7622dc09a801706e6064c7c480b703da409c20581650c8e0d3c195852b03ae02320b2cea705d6168400540cd803618ec4348587022a05941ce8c6311b64c0c06690b282cb11cc17441158c7618f41948e65037d006e2398135003604540b2863f1cfa161c2dd84c5037e05ac0b6850302de0bd41a28daa82df074c6c58da71b8a358c083822e82db1934324850f218242ac8bf92f7124905ae27b8cbf0436059e17a894b1ac5059600d814d8b0e305a09ac4f91f1e49ca08ac4730a1213dc2c38366803711cc30180dd1cc613248958f5d10d239f494a85bb098a006c300902d07fa0e4421a83ad02ca06d40db811505de059c09a8b1e822b0e740e98e3324d205aa00dcf5d0b76074c301847309924a5473e84c510d244ac00b85fb003647240b483fd073a10d408a80df029a451c3d8816702d728140468a57094642cc015891503fe149439341678b76074c6e88c2f25920232015c08d223a042401541658c06160c7ae8601077616cc29641638c2e452204dc3290135032e09d89168113146c2be8dd726e2032c2a48089133a07aa0afc01711cd0566391871f0ab904e609c8014829f1b0c3ad90a70571035e30c83231e1a0d3c256913501ae1dbc19a4141a0ee013a09dc017002904e600b8928826f0e84859413581220d542178daa82673a840c78767250504b626491f8823f160c08f41298bea46fa020d2e30081049e19f82aa823f458448f41198aa61dca08bc211200d043e00b8b8a821705c41874105825a3ee207fc3dd179503e62538a7281e3023c12b40ef842233ea06ec4c91ce9033e2be82dc819715f43378ab9042e3b02064c3271eb9031e1b586cf191e32f4086810b189a033c63640c185da14da05dc24302b102b679081028113185c2be8db30a91021631287590ebe1adc32f80679c8a0b348ea40658b96186c34b826a80bb2ac406e404ba3b60c5a023c76f0625010609486b280670a2c0e080c8805f33443188cda8047071414881fb26aa1a8a00bc047008213cc00b9345065a3cb4259804b00ba1f3403380fb0cb605ec861816f002e017402380231e5a00bc81584d11a0206fc011805d05f20192017c06700ba13cc00b804b01f63cb425986290eb23ad43929345065a01043e680470cb605ec8618b7b269e15e42e9882b0ad600bc786866508021fbc019861b09ba04ac7dd881f2036008400780850b760fdc127843f0c02157c2b481bd073a144c3d982bf0a6a2a52042c1d9044a2562033c0470082008c00b85790b7e13cc025805d00ce236c044808500ba008c3e680170af213cc9a285d3008e40ac0b8887b09be01043f7803312120c2c17987751836411421240898082008c02388db00ba00cc044890902fa0bcc60d4089808e019c00b85790f9a010401188db0fde00cc1fb855f18c5019e01180171e5a019c04484d100cb011c2f8817d091e005c30d805d0f9a11cc1dc926b1ca63c5c032408980ce01040198023002e15e42e9934f00ba1f340448127014e00bc08f40898082008c02e804709e6005c2bc85bf009602161958775133626944bf89d713a6259c14681c91159019e011805d05f1011e00b84f300960174020891301f600cc01180f08083008c00b85790ba63cb43e6834d008217fc99c80c6808300cc00b861b0f9a4d3c0d490f9069a3cb402e84f30082011c20084291359011e0208017069a00cc2bc85d309e6012c9a2934f0c361f341b087c702e218ec3394041802e3cb42798023069a15e42e987cd268a138c0b880c6806703a40238041004613cc00b804b1e5a)))) (q (q (q (ReplayFast.packedGroup 6 0x8428887ed08f204b401281d320ba0c947708245112a0dea012c025001e3ac473a804922c24444316806b09460dbc1b480c9005501ae75886ac8057008428884790a1a39d427c8b9502910096010851108f2004c04f9110804304b475891610d5a3ac473a800f00920dd40128e7500d600840ef818f06ea45840078eb10c060efc015807b0406023405593032166184c0f081c502b2402a03dd161010501ae0c78e7506ea3ac4007804922c21d4c3b4873d03de128c658807b262e1422010ce751d6201248b08603004200ac035808380f60f6c238850880d739d41018038805707c40528dcc804306440c78e7506ea3ac4007804922c2004c0108f7900fa02642514021a2c239d4758802102320dd40078049004b128c7588e7506e20dac064801304064c3c1fe8505126100860c78eb1001e01248b081d3004235040559303216607840fc402180d612e4015401381423ac473a80150092004c0ef887106e21dd40508e750026077c758800f002a012443883750f3e009401091610035008604180210bd22932050c0a101d1008607a8c99004235d2050ceb1001e0054024879f004a004c0ef8327016a063c5cc8775010727d464c8a7f13bd01ae96481c32165004e3018f3d1d6239d400780150092180c012806b018a02848b08c47225611cc1b881911cfa065404183931eea004c1d28ac2810703a40418d408143005405082390a19028600a80a101b2031403580251d62003c0248e7301d206544388d41015642cc15380c681430364062806b002a0094758800f009203a40ca80a11a81036606280151d020364284851108be3dbc0c88f610f1d036673a80c500d600540128eb10092180c9498f650c2e1d4c1cb8633054a159c01c822f11aa031e15c86c50e5204e48a1815e818b005403580b5031e4b3c75083270c06031430b87ed0f86399417f81731dca21ea062c589222101ae758801500d601267a0804880d739d400a80250b6e047c00782290d5e3ac43018f950d5a128a012c60303a63f4c2db8e651cea3c747588101018a15042db811f04521abc2a9877506e221c409c802500d5031608f85b704521abc30180691cca02b66818c630f0a0d2a041d0b30156485c778407b88be3dd42c0874680d303a477b90591fa5012687b850c80673ac419380d9031e21c2015c1d31a8a353c07a89f480430a2c4ef400f804200ac08e800f0c2e18cc2be80691d6201240e981c5189602ac01992c880931e7c7588069004200ac3018f8b174a485c4c3402b801e185c319857d00d226fa010c06912e5003e03489c1001e2a0c75880690042261c8f189be804347e4010400f8042003c2c181290c65003e007879f03a5003e3cf8eb1001e00ac02480ad01050126758800f0056031c03d870d1e82012203dceb1001e020c015ce470aa6194c08c8c2f1456041c4f1400f804201a4758802b001e391c0f7855303e2194c008809100fa3d0c03d402b8b0618cc21885f5237e10142dc92a907da363c7bc400f80d23ac4007873d03a618dc080879f0746042a007c0690056003c041c0691cea03a4467803990e20dd40ad400f9d620404081800f011e1e7c03d402b80d23ac401581010212003c1928082805701a4758802b102a00e496e80ed018d00ae73a802100d23ac4062810d06ea295c01580c6821b0314085c871018d04260808395001e4b72063c1df121624ec8f18938818b1d4c6fc40ab918e03944b440a187c625ba024c10b192100c629f8588804b21c43de4021804201a44674021821e01a4758811b130e078407180ab1cea3ac4063810d1c8e06cc0f7855303e2194c01292430042066c04880a1014a04ac08088710f2a01241b88f5d021233fc63f8cd9199a32b464583c1018a015c10f80310cb20802084c0e301560424627911d0de2319c635821f18fa0bf488389fe821b32f40868109191e3d04636411d80d203a208dc0ab00d203a42618c5e821f01a44e0410b94ae043404640b79e420c6a05ac18f225501a605a8069016e058c54b40b780d202d405b91110b022bac5d140b7816a3ac405b86330c2e2ba4515828b22ca1b1432f85df08ca3a8400a40b780d202d475885830b022f3c5748a2b054e48445e98791174500ce153803280d3444400a83271eba01a40c78ea10fda4b3c3e183270b6e0bfc2c481731bae21ea034ce750c5a0c9c00a818f1d421fb47ae8c8905fe01a46e180d10686043a05ac6030a9e02dc05a91110b1216e473240cd878e3b0c1f240b5816e02d42a783271d62033408d85f723de18cc2c48775023a063c7ae8c89021614fc076411d82360c9c05b854f0bee18cc2c487751d6202d451381c115b607848a79164823702dc7588e75016a033408e813301ca046a099c0ab0a9e180c4f781e1098603946b68d510c5a373a08eceb1016a0c9c071811b13de0a9c0f092f1038a28a43ba8a1c8237070408e82be82171b3c7aa4069864e3a847ae925d08fa01a408d40b7816a3ac405b91110b06041c2558ae70dfe44940fe82a5055249a455d410793de478c51440cd921612ac47240c9a3321df205ad1111d62153c3568eb114a207842a780b50b062a547588a5104ca278c05bc19f002902d62c480ab019214f40359293151502a631b8ef680d72b2465e402587ae0f6401281f2808b005400b8f6a803711cc00d85ed0c3a) (ReplayFast.packedGroup 6 0x18742fa85ed0bf217dc178827f0d9e116408c855300063fac0f78e39013a0244008807d00b2384414f8e2a80b3161c171858a80af2bdc2558a3680ab2f0c13f8ae280a70b8c04040518686193c4ad90f2800f2dec33b8345215632fc30e831f201e08441569113000e03c46594047895600d2020c343064e0e7c10586df192601b418c8173201100f609d8948804b18742f68e6501f6185417b90cd20b231ec30385f50a1e49cc28888b70c8213dc87b82a1096616a4012843f008200f41a9889d07f209b406d404183fa051c881811303be204c0654025828a01bc09e842d014e03841068024800b020c00280410eb2011c31286090606172c373899123d90106047808300f6105c020800500b21892020c08f0ec61bb475a8083000a014c02b804100a206f402e813b1132202c02a82bf04160c8402187cf01c644dc03c90a1201a39c4692405d8daa020c44088050dfa20ec0ae87c880a31b54041800500a2132c440815d10761bf44024051827622640418005008e015407b80428083023c36a808300a2181428e804104862c1c02e40418a5e020c40288810dfa010202ec0bb00ba0152047c0a10fca1f743f486d501061bf43f0833f0f69020e04180050132023c7f140999162005c450408f8e6e1d6c035408381060c0c04787590daa001402b80ab205e0262055c0ab0c0a020c181808f0eb21adc002804700a6015c3f9902f0fea1a6442f40ab81060c0c0028057205e22e2052c2ad02a60c743b79344813f146c302861d014a174c0f48f2f1a1215fc9a54083811e1d640418005008e0d6c07d834f00f5020e04787590d6e011c02980570fe602ac04f80830fe902ae0418150813f1b54002804706b603ec37e8083108e434c45081250fad020e16d88850b7e47b2023c005008e01aa02cc0050c1a182c41440558daa202c37e883c808f1d6436a8083000a011c0aa809f00aa41dc10e8699064a22e440886fd10860d0c105831080ab0b6c02c80570b32469444285e7060616fc36a805500ae186c325832d06860c1c09d883c813f00140aa87590daa02ac3f887df013e02043ee86fd0fc21ed409387e8813f1d6475a81bd1fd21f72023c75905b6020c0238fe3013e02b410892d1114102b63ac807b815a005436a86fd00f502b609d880a813f020c02387b9255a001204cc1510dfa211a023c759013e1adc02980570132011c05688930fb902b63ac80991f060542023c759013e1b5437e804681571d64050c6b700a6015c44940478ebe197c02386770b7e47a483b87e0808f1814028831f055a403c7d0833d042219dc30e90ab222616fc94c91e90a361fd413c804681330b6c04c409f85b61b5440886fd1086084445c80998d062212041c7c5013e1d6436a80990106329c42a409f800a1894305885081332004411800510a603943cb408f800a01ae0228628800b04ec00287ce808320ec0208882800b01ac0028014811b18644714083906e1bf4400400580b2015c00283291eba020c11f8ccb21ca180c82c808c8107180c87290590106349c046c0172351020e041805300b230f2041c32921ca3d7411d823500aa014c0418d1f0296346c046887f03ea3472046c18d030e08144d789830119020e872860320b2020c092842123ce023604685088107439400b8082811b132404c40839a0e3a6409840058106001203ac13f105d01360e08dc0800b0014191804d002e202a026c07501ca013403dc017107901d602980570f2e1e043c986fd0db21aec3f940058c063d74002807b011a1e043ce87751cfa01d2046c0e5009a1f8441d8775011901d603a808d80a6015c072822d009a210a03dcf5d0c06014c02b807b02f6023c3ba870310b602343f8408f80a6015c42687e5011b1fcc3898f0480f70bec002805300ae02343f2879d00f603942d8822d110502363ba8e7d0e06034c44c4083802a01ac301800f0992023404780990fba1e04072804d0fc21f94381808281334394301884b20b2016402b88651106316c443408f802a01ac04687b50f3e1f22046c603011a001473287b8811b02343bd83271eba1e742d9877500eb1ebc03a87a8811b0874029805701ca08b4072804d01061f043ea87c9063e1dd2041c327031e3d740418843110622642d980d28107063c1938b5f0eea01ee41d80d3110101d602980571fc63fd435a406b802a005c451404d9fe61bf201cc621037d00962d98437087e01d401240338a5e06fa018c4b9153500ae07e8258804b01840cc4013830a370a007c0150042004c012818f1d421fb4007876124b9003e73a8021001e04e4012818f0fda0c9c75092cf0026180c741927d039631047328c890c5a0bfc1bd80d10c8e443c026400f804a063c3f68eb1001e012419380211d42004c30180331d06399464481cb05fe034477b80eb076a128a012c02100263ac401281031e8243dc04780a308fa142a012c0210026003c758802504520ecc466802b12de02ac09b84bd0df500ae0098021119a03a44d3802b001d009601086d1002600944dd402b897a317a012c013119a39d401080e90c0621c41b8863f004a00c405640259cea03a4010802510e206440098eb100723eac0f840259cea03a40108013001e3ac401291bd03de00ac09c80cd078a24fc06a8375191100ae73a8013007224fc3c240258042004c3f589a68043)) (q (ReplayFast.packedGroup 6 0x473a047c2910119020e0468291011a00140419219215e0544872897481070d6c0418005074248642938538811b023c0468527000a0e8429c872b0d521b1c04c836313c90266002800f0966149c4aa87a311ce23448b285eb12190236047852f03a6149c002860307ba29ac14d8083074236ec4d083b30e060232047c0050a5e18541ee808f101a077c53580c10742003c529898f0f3e2a441d98d7e811f00140e2808f000a0e840e2800f09660c944aa90bb077a250446880cb01c63d745ce925c811f24742618954811b42ec588402b8c2a442c17690ab068a19dc2c4856505c100965ba80b6803703a400d40218686382c0554005800a00ac01080250029018e7f4867c804b0094444805d00c6382c03381bd111201fe312806d8eb23ad4771899680cf18140e68053010217f42fa851f0e2a39dc70d406396320aa43128c650eb2038c75a86d5057206f40408161135501762dc85c88067099c07d4021800a00ac0108025009e00549568032808302440498874806700cc5d48b2b16b62f0425b81d5138900ce44d8321175216ec31f84730be617b488989c50e02411c413818d0345008600a8021004a050419280330b6a41dc020907905690106444815509e2250a019c03320ee22240208f671655010644482a90c4a4ab43ac8eb5057206f40168063138900ce83b92ad17c1008601083430066001c7448155138a0c943ba89b480670d0c6618033008218740aa861b20ee2f7c5788d8717c10106020834316ea43ca02bcaf5099501061a18cc3006645fc32584630b7e0a0c45381770e96069a015c005005600845c88015175e018c4e440338686010403f402b80422e44002805700ba16d445280330c6e080c00a89c9175e04541dc847300f2075c2b6802b0e024cec77d405d9392081c5d74057804200140128be900662f8c02b8b6105220b2490b8ccf0b821cac37686a90d8e44c4774815700b9015e0108025074e00ce2dc86051cd22722002c025004201b4002803317222d84033808f00ae02345f48a37006a02640fe80ac80af02cc2bf8d15006a41541308056816714748df8bae811f28dc5b085bf011a023c3468eb503823fa457b8153139102b601a89c902a6015a04cd1a50e761af48e2408f802a0fac38a8bae811b34045d74067804206fa019c06d00660094002802100ce070423d8edb0b7e436c5684067837e020c03380811d82222c04081bd0c4a069c3ac85bf0d6e089c0fe8ddf21b603ea033c1c11a023b6c82081a700ce16fc86d8ac480eb07f488a406787de1892019c06d142a00cc5188083143e34045198fff10b21d7c51a86a7039a06f40fd403380da008401940058042009400281bf00ce023404081cd0106340403a8a3510b228ca03ac1c100ea023a046c067146e2cbc5b0828d0382237c5f4851d05c62eba033c1bd011a28dc5978b611dc60a3436288df0d76197c0338be8811b06f40468075140102360de808d1622023c042860b1649023e58880fb0c3a222c169408d837a01d677186c70ec601d2002ca1516822c64012802117220a34154886f000a2e34685833708f5001600282a90c12319432e81a725120a1424c83330662171c1048de480db0094010806d1356013c2c98b7080eb222c312406d80da01d40468099015a02cc2c9808e816700b40de8edb15dd02b6444862506721d642c98eb5005a06f47718edb1579026603a808d06860c7c04c8775005a06f40558edb130902ae18f8b5f190a063c11892a1122102661a18075011a023c1c78f211e52420c2df847b145d023e4af81c11db6262a046c60500f619dc2df8075011a11ec500408d997e005444486250eb23ad477181bd010207340298d9d0e2901d63028a3700ea19dc2df807b0bc22cba03dc0070e2206ba03aca370516015c01a806517d2238459782f5186101b60368a3717c60a2c37f81fd26ae1a8c91f81dd00ea2bdc2d7921717d2172c1e7855880eb1bfc0fe900f165e0aa4487912517d24aac01a406d80da149c360406d9462070423d8edb0b7e19dc5784025804229ec5428aa500da29ac44586250ec61bb41cc806d002a2a944ba8473111618945358701037e27942db8025059501b65528a8503be005444486250eb22a4439284bf12ea164c0318a9f240a27940aa8a9325560542026c27f154100860468021009a023c535404d84660a441ad804d0b0201ec5428aeb12e9013630a806c804302340108075052202641ad86150c0608cc5eb8e63178212e44e28ba920b20a6c0e9804d146101d6148835b0a5e071490c8539002a333c791839d22c2132406e8bab113e271c5f282ef0036381c03a828881330a548fc816312862514148884880430234010808f852a003a010c08d123a00548b084c9004204b45ae8b5b01ca2e5a046c09906b60234177808e811b2e2402780cf013229ec49480e501563a9c2df8b890522013c05080ad1632023418a851d01ad02b61548fe70cd102ae53d832d069e3ba467b8b188143185432684ff02d20b8204cc04f168202245c68099013b0d1433b82ed078502665a0804f15a229ec25590771429023e568804f059e2e34356827e81070a2c03ec291141101ee902921914d501b6731801480bb07dc771819d04d20cec34e81e2805f00bc66c4011800a0a347258f05050e060c05984670e0d000e30d8615006a) (ReplayFast.packedGroup 6 0x1c0098075033e063c3e1813b0a020144020802f1db222ba017c00700a61f0c009819f0a02188403a813b031e014485f807300f20c9c2f6802f005901d61a48e888027014c3e1813b010e004c03a8347068621ec5a4868500de37a203ac62100a6001c744401386923c84009400780a60c9c09d861d197e0d148558677002a1f0c0c78c85000e2dec03a88a7010e0c9c7908149104a01bc783932e80db04ec4da406182760d5a029c13b00a601661ee800480a704ec029867700b1014e029925b00da0184265808304060f541db82e88107115c370406180da0184192925b0b76020c1ba8c250c7d020e03085bb00da0c9420480831ce6115c05f9337115d020e036805324b6013c3108083215624f428184d28107496c31082f519d501b609d8061064a01d4029806d0baa32fc02c406d810601842e6806d0996022482e88a681130184192813b06f60d1402c406d8b9a01842da808300da0c9403a88b7114e030c053408380da014c92d804f0c4240fc939868880db0184192806d00eb09d4149406d88ae04ec030807500290186029806102aa3b4c31287591d6a26344b1916512f1018692d862100c234bc84581d31a6a371a030c05324b6018400e800d03b2415c04a406180a62dec33b8cbf24b6013c31080611256256c4c082750172021c2d980ff1fb233e460b836f208901860298b7b0cee496c027808703a6065c066812110f5014e31080150106014c044863d00da01ac3af865f010619dc2df801d001a016c03081d90996353421d40898c3604ec041806d01de04bc9558fad21560d1492d804f0c420224006805b0116415c1bd871d000200740ec4089802a020c31080538612021c02981b8810700549a78dd7027601d602c8325068a2dec07880a720e6103c830406d827601660aa89c480a74d3c6eb861b08ee21ec27c88ae8097188402c80278c3e009c025821d0c0a146c1568601069e027c052813b22f6085430f834f18c1012e02e807500a615c430f80270096188417c806c80eb0174044861f004e012c03587630dda1d6475a8081037a281c15f80e312ba33f450f406d80ea020a025c04b022d017602e8027808a022403587591d6a023477181c100da023c12180530b26009c7b482b30fc5009e04785b70a36022403587591d6a023477181bd0a960ea40368053048600541d8886b0ae2181430f802708b615ca013c61f0c0201ac3af865f048e06ec52f802701be1e342b5869f213d0236047806d0486005404680171401023604681c101110236044806b0eb23ad4046408f811201ac3ac8eb5010206f4046406d811201ac3ac8eb500da02040de8ee3132901b600a806d002e1f42036c06b0eb2022400a808f05521b540368017269e1dd45bd90510ad60cac43d8071173e3fba036c5b70a3601b40de854b0762014c43586050112232c1d4806b0eb21b5404e9077013226f204ec5b70a3601b40de854b0752022415483b100a621ac302806b0eb21b5446590770132257c25d89aa8133187c52f848f03ce06ec0fe82471eda3f9420a832d022648ec271408f8276265a036c13b011201b403540538132023c28d805304e215fc68080890c3e0274156901b00963b047e98491014202ac7478125133d02ae30287cb1362417a050c0890132146c02982710c3e3404047809d00960c8c4cf404b855a084419e831f0095027603587591d6a06f4771894700d61d6475a81bd1dc60ae406585e31de90266138862120ee0be2047c27106b62182044c01500d61d7c32f8017011e02248f68f0b0b7e176423280990b6e22dc205856b00de25d204cc017150902261a2832d002e01ac3b186ed011225d47058ee913b9023e9a780170c0a187c2d890230a42023c73e8d01057a079c2b08974811f172c302877101f20b7c20e408d9dc60afc07280ca809b06f423d814f0b7e1ae402640898c3a005400b8d130c520b2c53540838c3e146c1568605256501d62b290da809b01d468a402f8c7e093481040019a4600040228a2c805700ac0178083001e0a6c4e28aeb175100be041800f00562d6c14880051782250c25e802e8057003c01580cf001e00141ee8993009a022448e8935128a0f14046829b1c162342046c005052224d425a808c8113003c002808916ba2f0c14884bd011e0a6c017408f9c16271a046c22b1c050226002804d07ba264c007808915222d4c148808f011a0a6c51281c119b600bc1f08ca30a82334a047c00f19aa0a6c046ce0b1379022600284bd078a01561c18cfe809b00141ee8993001e00ac050832d069e01540448a91009a2a82044c00507ba264c0468b5d01122cb2046cce1078a2d4c592808981ca33dc7744055800a0f744c98935128a01361e28ce080571854416922105de15f4356802b121a09fc4a2402b8d5a015400283dd132612cc015808f015900ae0268a52801f020c00283dd001e12cc0158a9f015e2a440448aa1078a027452986ad124e09fa015c00f000a0f74041802b128624d4044894513260f1404e8945121a1ab40f080aa8057026407280831782003c259800507ba00ac57882a701ea023204cc00f000a0f74044899301320274056caf315c60f14681863119c102ae65a86311bb9026625982c10d5a023c02a8bc30c620784660408f854e03d4072808d9fce0442041c08d000a0e84041808f038a))) (q (q (ReplayFast.packedGroup 6 0x42ed807d0022001c004832300d6005c00080030fee0b2c5a5877500250026004801f002201ac3ac8eb5002e00040128ee7055200bc0028a35098212548ad8027146500be3ac8eb52479009600b800314020b2c588401f8022002403587591d6a001c00b8621003602040de804d1dc6280200dd2e3085e024423b806f0f362274268401380d600042638b5a802301ac00b80010006002e1cd8a6a8013000401c4007800e005c0008003111218944d082cb12bd001e00b89b5001216d40038b7b002e0004310800320fe10bc048847700e210fc7ec838d0016181402e851d160207b41ef82f913f1002e004907f000e10bc000801700d61d8c376862100220cb4290800b08ee144400d84d08017005c0038001001241fc217847700e2000c03587630dda16d421f8b7b01223f641c68011065a192c32685a50b421484049883904aa015c31d803f001621dc6d640118c4200440bd801306be246a009d0c31341004623b89a106ba0a0c0614009808a000400b80070c42002402e89b50fb6005c12580668013005c4da8009000e16ec00980110035002600480070b76004c0088b7b000218840018025005e024c00f402f8b76005c2ea80a726ea1922012c62100120004048801f89a23a8a004c0070b76004c0088009002e000c0978b7b0c421004239846f08ee21ec50c858506aa092491689968027007c23988b680234d3c82885bb16f6005c2b5887b00e23f247ec4009800218840194007800e002400b89c4800f005c4c4800100420f440e781bd002e3b6c4ba4003802a005c0038a85000e005400180170c2a2a92001c015000e005c30e800300862a7a001c6070c2a186c00080150006001c00b8b010022382c4ba401194d606f404289e4800f000c00a80170c3a186c30a86070bea17b400980071cfa0094008935d005e00dc0de8b00806f188c3ac8eb500c500be2599365210e0eac1718e8b1c0d004601780250006001c2d980150026186c2fa801109664d941d582e30076381a008c61d002a005c0098001004a00bc30d860713120a9c8338e231dfe189c3748743037a1d5c03386c905a2271c4af89ab00222682017c015004a000c003907f0026005c30d86071c1602ec0e781bd00fd00962f68015000e004c00b861d004a416400489c4804b00540038013002e18740218bc10026187400a8007002e010c5788013096e17b430e80150006001c303861b002e010c0128d590ec61bb43ab86c90eb21b5477f802f26ba2cac431832f1d522902017c013002a001c30e801700862712012c001002e2d6a003c013002a005c7b580250026000c30e86070bda00bc003809b0012132c0de907b158100be0128013002a005c30e802f006b2ea40e48a1e804b004c00a80170c3a009404081bd005f3bfc56e4025808a004e30a8015002e2ebc0098003002a17d43ba8025237e0eac1718e071d163c4425086412049009600a80130006185430e861b0bda00f41a9804916020bd40348c728027185400a8017175e009430a861b006a00bc0278e6f000616cc35784d1002500be00a801700b1009630a8015002e43d430d80350c3a2bb43db8bd0802712d471e40038c3a00840018015002e185487a861b0c0e2a94010801717c6008401a8013002e0094153873507420012012c01715ee008600080fa8007005430a861b006a18740108025000600bc52e89eb266e071c53a402f802a185400b90f50c3600d430e8af70a32181c153874d0e5e4822001c61d0c2a20c45248e0b266e000a012c615002a005c5d74021802a005c30a8aa5002a005c30a861d15ee185430d8046800f17d42fc80068027145428c8bf8800f15443218cee8003001c83b813b000e004c2c9803700020ce402588e88003014409d80070026164c0108037005e00947d6812f0c42146c0308cbf068a19dc0298c431302019c04b80910b161bcc268800106810186003813b0026164c19c405380420182028c0070026164c07440379d82008400380130b6e00bc302813b111a07441d880371de5009601080070026164c017860502760c7c1a1917f102e04143254021800e004c2c9813b0c420194010806b0cee1d642e78b011d6a06f47e9904f04460a9415c897480430084009800725c6164c0798343005e04ec01285a28043001c0108065039d00ee236878a8043001c28e803a802700bc003860502760204010801300a216c428e8fc709ae09dc0d682191bbd014600a813b0042014404980a3016226d2028c02100261df40038015010200bc302813b00a2224444689b5064e244201dc02f0c0a04ec01d4051800e00540108013010200bc302813b0c96014428d803a8027001c00a813b197e0d1433b8027002601464c08c851369004e010813b005e001c3028081111a0864009403b9fa622340919088804300bc0038081004200ec15d84ad0c420d0c8bf860500f604ec1c78e87053900ee003802f0686192c8bf8605063e04ec01d4021805e0d0c325917f000e181418f813b004200ee0828305102d00be01d802f00d900ee0288007005e020400a861b0c0a04ec1938b5f0c7e008401d8b8f217a3ff415186850c8a3212028c015005e063c036402f800e164c09d861d0671004e7608dde800f00540038053064e04ec31087c3031e004c03a802f0d0a13dc45390f3168a0dea017c62100a6) (ReplayFast.packedGroup 4 0x1c302863b0c0618e400484731816006416c825100160bc2004c0111806002460a401d8022300c00980070bda302460b81f5180a15943254013982e181430185868023003460b83fb182a181424c80a917fd00369698c168017021c43640078016001c301881b09a2309a005d2d3000f001c006805f003a016c4049056801318143018077261207147ee8bd0800f17b40048007140a02f478d400780124c1c3018375000d0026004800b1806305c00486030016302c17c80110006004c00f8021038a00c2009cc170012180c302800310da004c3018021038a2a3a010c6050c062ee200fc6030966421c6da401386fe3052008c6050c0600f40ef822f005a07141bf8d8d1829002e31d92d724ad0026074860317fe000c46d4007831e08f46114003802a005c00280090006011400380010c42099a003c00700060ca43df801716f601042b583dd000e000c70586210b0a3ada004c017000a0f7400080070006382c310802107a2026c2c293048007001c00b80010006002444486250eb23ad4009800b0022007c5188fe9008600d200fc001002e222431287f705962d6a005c0170015004e00b8ac5059627c2008c0170042004400088890c4a1d8c37685c314021eac50440118c0a16c48664009800600241a7864b0b7e01ac3af865f002e)) (q (ReplayFast.packedGroup 3 0xf7400a89bd097a1eec1e280551c2d003600089a1001625d411480231389002e4ba80e501d2314c3188c628013243c5f44001801e00044e44007803a004c0068009000e181431d86030c7200440e982550016304c6028c0b180e305c2c683dd0a9e180c17a82c107d21a8437c85d71832158c00c401d800e3024004801d1e2206ac7e2803f005218140e9821d0026180c6098bfd181a175c7d88c1718320e042b18c0e803b00340084019981e0e141298c108023002c0738c02801b1814301814d0016002460b8c130aca175c60c400b800e3022004c00d00120fec60b40098022300c0038c0901ce00340088c03003a) (q (ReplayFast.packedGroup 2 0x1c0058b2f0002416451b90f5178e2a94002800d15ee003c5f1801b0011003e1d08ae4801b001c0058b2f0002416451b8aa50c2600345b083270b2639f45f1918b17d10036146832f186a4a4481c835d17d207f45f186eb22c63452005c00700021c0c8b68be2800323440028003139200344e380010016) (ReplayFast.packedGroup 0 0xa8017002a00ac0018baf002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29615 : (runProg 6 (evenMask 217) (s29615,get4 s29615 0) p29615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h42 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h120 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29615 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4263 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R Z5227 u45 45),Z1044,Z1044⟩,⟨(R Z1868 u68 68),(R (R Z5962 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7715,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z297,(R (R Z4523 u38 38) u45 45),Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5359 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),(R (R Z6761 u4 4) u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3424⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4793 u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5494,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2485,(R (R Z6866 u4 4) u68 68),Z2485,Z2485⟩,Z3665⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4953 u14 14),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u1 Z1663 1),(R Z5674 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,(R Z7250 u28 28),Z2700,Z2700⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5261 u38 38) u48 48),Z1079,Z1079⟩,⟨Z1921,Z6446,Z1921,Z1921⟩,⟨Z3071,(R (R Z7761 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R Z4635 u45 45),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5392 u45 45) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,(R (R Z6794 u4 4) u68 68),Z2196,Z2196⟩,Z3506⟩,⟨⟨Z631,(R Z4834 u76 76),Z631,Z631⟩,⟨(R u126 Z1535 126),(R (R Z5535 u38 38) u48 48),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),Z6955,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),(R (R Z4983 u14 14) u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 Z1726 42),(R (R (R Z5718 u38 38) u48 48) u107 107),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2757,(R Z7359 u28 28),Z2757,Z2757⟩,(R (R Z4018 u45 45) u76 76)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4394 u48 48),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1113,Z5298,Z1113,Z1113⟩,⟨Z1977,(R (R Z6727 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u127 Z3254 127),(R Z7846 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4704,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨(R u42 Z2256 42),(R (R (R Z6816 u4 4) u52 52) u68 68),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3564⟩,⟨⟨Z690,(R (R (R Z4876 u45 45) u48 48) u76 76),Z690,Z690⟩,⟨Z1582,(R Z5590 u45 45),Z1582,Z1582⟩,⟨Z2602,Z7039,Z2602,Z2602⟩,Z3827⟩,⟨⟨(R u20 Z875 20),(R (R Z5024 u14 14) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1768,(R (R Z5790 u45 45) u107 107),Z1768,Z1768⟩,⟨(R u56 Z2826 56),Z7518,(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4067 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4454,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5333 u48 48) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),(R (R Z6745 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3337⟩,⟨⟨Z436,(R Z4771 u76 76),Z436,Z436⟩,⟨Z1388,(R Z5460 u38 38),Z1388,Z1388⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R u7 Z722 7),(R (R Z4930 u14 14) u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5630 u45 45),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2644,(R Z7134 u28 28),Z2644,Z2644⟩,Z3863⟩,⟨⟨(R u20 Z926 20),(R (R Z5197 u38 38) u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,(R Z5824 u45 45),Z1820,Z1820⟩,⟨(R u57 Z2939 57),(R Z7632 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4279 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,(R Z5239 u45 45),Z1056,Z1056⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5986 u4 4) u68 68),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3020 57),(R Z7732 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4590 u45 45) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),(R (R Z5367 u38 38) u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6772 u4 4) u68 68),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3433⟩,⟨⟨Z550,(R Z4800 u76 76),Z550,Z550⟩,⟨Z1475,Z5501,Z1475,Z1475⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R (R Z6872 u4 4) u52 52) u68 68),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3708⟩,⟨⟨Z794,(R (R Z4958 u14 14) u45 45),Z794,Z794⟩,⟨(R u1 Z1675 1),(R (R Z5680 u45 45) u48 48),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7254 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4335 u107 107),Z35,Z35⟩,⟨(R Z1099 u54 54),(R Z5279 u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1954,(R (R Z6713 u4 4) u68 68),Z1954,Z1954⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7766 u28 28) u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4652 u48 48),Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R Z5398 u48 48) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z6799 u4 4) u68 68),Z2207,Z2207⟩,Z3515⟩,⟨⟨Z644,(R (R Z4841 u45 45) u76 76),Z644,Z644⟩,⟨(R u126 Z1546 126),(R (R Z5559 u45 45) u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),Z6978,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R (R Z4993 u14 14) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R (R Z5726 u38 38) u45 45),Z1744,Z1744⟩,⟨(R Z2767 u125 125),Z7490,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z5308,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R (R Z6733 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z4738 u14 14) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨Z2285,(R (R Z6822 u4 4) u68 68),Z2285,Z2285⟩,Z3572⟩,⟨⟨(R Z701 u110 110),(R (R Z4881 u45 45) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1589 127),Z5596,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2610,Z7083,Z2610,Z2610⟩,Z3832⟩,⟨⟨Z882,(R (R Z5034 u14 14) u45 45),Z882,Z882⟩,⟨Z1787,(R (R Z5796 u48 48) u107 107),Z1787,Z1787⟩,⟨(R u56 Z2832 56),(R Z7578 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z4079 u14 14) u38 38)⟩⟩,⟨⟨⟨Z284,(R Z4478 u107 107),Z284,Z284⟩,⟨(R u7 Z1146 7),(R (R Z5341 u38 38) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2049 56),(R (R Z6749 u4 4) u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3373⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4777 u48 48) u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1392,(R Z5476 u107 107),Z1392,Z1392⟩,⟨(R (R (R Z2422 u45 45) u48 48) u63 63),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R (R Z2422 u45 45) u48 48) u63 63),(R (R (R Z2422 u45 45) u48 48) u63 63)⟩,Z3616⟩,⟨⟨(R u71 Z736 71),(R (R Z4937 u14 14) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,(R Z5636 u48 48),Z1637,Z1637⟩,⟨Z2651,(R Z7156 u52 52),Z2651,Z2651⟩,Z3875⟩,⟨⟨Z961,(R Z5203 u90 90),Z961,Z961⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5833 u45 45),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u57 Z2947 57),(R Z7641 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4291 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R Z5247 u38 38),Z1067,Z1067⟩,⟨Z1902,(R (R Z6006 u4 4) u68 68),Z1902,Z1902⟩,⟨(R u57 Z3033 57),(R (R Z7739 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4602 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6782 u4 4) u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3446⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4809 u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1487,(R Z5513 u45 45),Z1487,Z1487⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z6879 u4 4) u52 52) u68 68),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3716⟩,⟨⟨Z804,(R Z4962 u14 14),Z804,Z804⟩,⟨(R u65 Z1695 65),(R Z5685 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z7268,Z2735,Z2735⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4354,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z5286 u45 45),Z1103,Z1103⟩,⟨Z1963,(R (R Z6718 u4 4) u68 68),Z1963,Z1963⟩,⟨Z3117,(R Z7806 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z342 7),(R Z4659 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5404 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,(R (R (R Z6804 u4 4) u52 52) u68 68),Z2213,Z2213⟩,Z3522⟩,⟨⟨Z651,(R (R (R Z4852 u38 38) u48 48) u76 76),Z651,Z651⟩,⟨Z1555,(R Z5566 u48 48),Z1555,Z1555⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6990 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R Z4998 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R (R Z5732 u38 38) u48 48),Z1757,Z1757⟩,⟨(R u126 Z2803 126),(R Z7502 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4435 u107 107),Z194,Z194⟩,⟨Z1124,(R (R Z5318 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u71 Z2007 71),(R (R Z6737 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4743 u14 14) u45 45) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5446 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z6829 u4 4) u28 28) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3579⟩,⟨⟨Z705,(R Z4896 u76 76),Z705,Z705⟩,⟨(R u127 Z1594 127),(R Z5604 u38 38),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2625,Z7103,Z2625,Z2625⟩,Z3839⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5040 u14 14) u48 48),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1797,(R Z5805 u107 107),Z1797,Z1797⟩,⟨(R u127 Z2868 127),Z7587,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4092 u14 14) u45 45)⟩⟩,⟨⟨⟨Z289,(R Z4482 u45 45),Z289,Z289⟩,⟨(R u71 Z1161 71),(R Z5347 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R (R Z6753 u4 4) u68 68),Z2061,Z2061⟩,Z3380⟩,⟨⟨Z499,(R (R Z4784 u76 76) u90 90),Z499,Z499⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5482 u45 45),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,(R (R Z6852 u4 4) u68 68),Z2429,Z2429⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4941 u14 14) u38 38) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R (R Z5655 u38 38) u45 45),Z1644,Z1644⟩,⟨Z2660,(R Z7178 u28 28),Z2660,Z2660⟩,(R Z3931 u38 38)⟩,⟨⟨(R Z968 u84 84),(R Z5214 u45 45),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1847,(R Z5843 u48 48),Z1847,Z1847⟩,⟨(R u121 Z2952 121),(R Z7687 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4299 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,Z5252,Z1074,Z1074⟩,⟨Z1911,(R (R Z6026 u4 4) u68 68),Z1911,Z1911⟩,⟨(R u121 Z3048 121),(R Z7751 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4627 u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5386 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6788 u4 4) u68 68),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3471⟩,⟨⟨(R Z625 u45 45),(R Z4824 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1497 u125 125),(R Z5524 u45 45),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2518 57),(R Z6915 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3753⟩,⟨⟨(R Z809 u76 76),(R (R Z4972 u14 14) u48 48),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1703 65),Z5696,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7285 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4376,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5292 u48 48),Z1108,Z1108⟩,⟨(R Z1972 u110 110),(R (R Z6723 u4 4) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3204 126),Z7823,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4679,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5413 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2246 42),(R (R Z6811 u4 4) u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3530⟩,⟨⟨Z683,(R (R Z4870 u76 76) u107 107),Z683,Z683⟩,⟨(R Z1578 u63 63),Z5579,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6999 u28 28) u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u65 Z856 65),(R (R Z5006 u14 14) u38 38),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u106 106),(R Z5741 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2816 126),Z7513,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4446,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R Z5322 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2016 71),(R (R Z6741 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3325⟩,⟨⟨(R u65 Z427 65),(R (R Z4747 u14 14) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5452,Z1372,Z1372⟩,⟨Z2334,(R (R Z6835 u4 4) u68 68),Z2334,Z2334⟩,Z3594⟩,⟨⟨(R u7 Z714 7),(R Z4924 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1600,(R (R Z5625 u45 45) u48 48),Z1600,Z1600⟩,⟨(R Z2634 u52 52),(R Z7126 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨(R Z915 u90 90),(R Z5193 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1816 u107 107),(R (R Z5818 u45 45) u48 48),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z7595 u28 28) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨Z293,Z4494,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R (R Z6757 u4 4) u68 68),Z2074,Z2074⟩,Z3386⟩,⟨⟨Z515,(R (R (R Z4788 u38 38) u76 76) u90 90),Z515,Z515⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5488 u48 48),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2437 127),(R (R (R Z6861 u4 4) u52 52) u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3651⟩,⟨⟨(R u71 Z751 71),(R (R Z4946 u14 14) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u128 128),(R Z5659 u38 38),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2664,(R Z7225 u52 52),Z2664,Z2664⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),Z5218,(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨Z1858,Z5858,Z1858,Z1858⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4255 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4266 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R Z5228 u48 48),Z1046,Z1046⟩,⟨(R Z1869 u68 68),(R (R Z5974 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7716 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z298,(R Z4531 u38 38),Z298,Z298⟩,⟨Z1182,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R (R (R Z6762 u4 4) u52 52) u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3425⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4794 u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5495,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2487,(R (R (R Z6867 u4 4) u52 52) u68 68),Z2487,Z2487⟩,Z3666⟩,⟨⟨(R Z783 u48 48),(R Z4954 u14 14),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u1 Z1669 1),(R Z5675 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2706,(R Z7251 u28 28),Z2706,Z2706⟩,(R (R Z3985 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5266 u38 38),Z1082,Z1082⟩,⟨Z1923,(R Z6554 u28 28),Z1923,Z1923⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7763 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4643 u45 45),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5393 u45 45) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R (R Z6795 u4 4) u68 68),Z2198,Z2198⟩,Z3509⟩,⟨⟨Z632,(R Z4836 u76 76),Z632,Z632⟩,⟨(R u126 Z1536 126),(R Z5540 u38 38),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2544 121),(R Z6957 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3775⟩,⟨⟨(R u1 Z825 1),(R (R Z4984 u14 14) u48 48),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1735 u38 38),(R (R Z5720 u38 38) u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2758,(R (R Z7360 u28 28) u52 52),Z2758,Z2758⟩,(R (R Z4020 u45 45) u76 76)⟩⟩,⟨⟨⟨Z88,Z4399,Z88,Z88⟩,⟨Z1114,Z5299,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R (R (R Z6729 u4 4) u52 52) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z386 u68 68),(R (R Z4734 u14 14) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1353,Z5427,Z1353,Z1353⟩,⟨(R u42 Z2257 42),(R (R Z6818 u4 4) u68 68),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3566⟩,⟨⟨Z692,(R (R Z4877 u45 45) u76 76),Z692,Z692⟩,⟨(R u127 Z1583 127),(R Z5591 u48 48),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2605,(R Z7043 u28 28),Z2605,Z2605⟩,Z3828⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1770,(R (R Z5791 u45 45) u107 107),Z1770,Z1770⟩,⟨(R u56 Z2828 56),(R Z7520 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4068 u14 14)⟩⟩,⟨⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R u7 Z1141 7),(R Z5335 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R (R (R Z6746 u4 4) u52 52) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3339⟩,⟨⟨Z440,(R Z4772 u76 76),Z440,Z440⟩,⟨Z1389,(R (R Z5473 u45 45) u107 107),Z1389,Z1389⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R Z4931 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5632 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R (R Z7135 u28 28) u52 52),Z2645,Z2645⟩,Z3864⟩,⟨⟨Z943,(R (R Z5199 u90 90) u107 107),Z943,Z943⟩,⟨Z1823,(R Z5826 u45 45),Z1823,Z1823⟩,⟨(R u57 Z2941 57),(R Z7633 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4283 u45 45) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1058,(R Z5240 u48 48),Z1058,Z1058⟩,⟨Z1898,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1898,Z1898⟩,⟨(R u57 Z3021 57),(R Z7734 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4592 u45 45) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5368 u38 38) u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R Z6775 u4 4) u68 68),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3437⟩,⟨⟨Z553,(R (R Z4804 u76 76) u107 107),Z553,Z553⟩,⟨Z1476,Z5504,Z1476,Z1476⟩,⟨(R Z2502 u110 110),(R (R Z6874 u4 4) u68 68),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3712⟩,⟨⟨Z798,(R (R Z4959 u14 14) u48 48),Z798,Z798⟩,⟨(R u65 Z1689 65),(R Z5681 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7255 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4342 u48 48),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5280 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1956,(R (R Z6714 u4 4) u68 68),Z1956,Z1956⟩,⟨Z3105,(R (R Z7768 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z336 7),(R Z4654 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5399 u48 48) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,(R (R Z6801 u4 4) u68 68),Z2208,Z2208⟩,Z3517⟩,⟨⟨Z646,(R Z4843 u76 76),Z646,Z646⟩,⟨(R Z1547 u90 90),(R Z5560 u45 45),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2551 121),(R Z6980 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),(R (R Z4994 u14 14) u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,(R (R Z5727 u38 38) u45 45),Z1750,Z1750⟩,⟨(R Z2769 u125 125),Z7494,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4426 u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R Z5314 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1990 7),(R (R Z6734 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z401 1),(R (R Z4739 u14 14) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1362 u28 28),Z5439,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6823 u4 4) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3574⟩,⟨⟨(R Z702 u110 110),(R (R Z4883 u48 48) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1590,(R (R Z5600 u38 38) u45 45),Z1590,Z1590⟩,⟨Z2611,Z7084,Z2611,Z2611⟩,Z3833⟩,⟨⟨Z884,(R (R Z5036 u14 14) u48 48),Z884,Z884⟩,⟨Z1788,(R (R Z5798 u48 48) u107 107),Z1788,Z1788⟩,⟨(R u127 Z2862 127),Z7581,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨Z286,(R Z4479 u107 107),Z286,Z286⟩,⟨(R u7 Z1148 7),(R (R Z5344 u45 45) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6750 u4 4) u68 68),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3375⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4778 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1393,(R Z5477 u107 107),Z1393,Z1393⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3617⟩,⟨⟨(R u71 Z739 71),(R (R Z4938 u14 14) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5645,Z1638,Z1638⟩,⟨Z2652,(R Z7165 u52 52),Z2652,Z2652⟩,Z3881⟩,⟨⟨(R Z964 u84 84),(R Z5206 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5838 u48 48),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7643 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4294 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5249 u107 107),Z1070,Z1070⟩,⟨Z1903,(R (R Z6010 u4 4) u68 68),Z1903,Z1903⟩,⟨(R u57 Z3034 57),(R (R Z7746 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4603 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),(R (R (R Z5383 u48 48) u90 90) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3447⟩,⟨⟨Z599,(R Z4811 u76 76),Z599,Z599⟩,⟨Z1490,(R Z5514 u48 48),Z1490,Z1490⟩,⟨Z2507,(R (R Z6880 u4 4) u68 68),Z2507,Z2507⟩,Z3718⟩,⟨⟨(R Z805 u76 76),(R Z4967 u14 14),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5687 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7270 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4356,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5287 u45 45),Z1105,Z1105⟩,⟨Z1966,(R (R Z6719 u4 4) u68 68),Z1966,Z1966⟩,⟨(R Z3118 u128 128),(R Z7813 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4660 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R Z5406 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z6807 u4 4) u68 68),Z2242,Z2242⟩,Z3524⟩,⟨⟨Z679,(R (R Z4855 u38 38) u76 76),Z679,Z679⟩,⟨Z1556,(R Z5567 u48 48),Z1556,Z1556⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6994 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R Z5000 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u106 106),(R (R Z5733 u38 38) u48 48),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u126 Z2806 126),Z7508,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4054 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4438 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R (R Z5319 u45 45) u90 90),Z1125,Z1125⟩,⟨(R u71 Z2010 71),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4744 u14 14) u48 48) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R Z5447 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6831 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R Z4899 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1595 127),(R (R Z5617 u45 45) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2629,Z7107,Z2629,Z2629⟩,Z3841⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5045 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),(R Z5807 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u127 Z2869 127),(R Z7590 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4098 u14 14)⟩⟩,⟨⟨⟨Z290,(R Z4484 u45 45),Z290,Z290⟩,⟨(R u71 Z1163 71),(R Z5348 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2067,Z2067⟩,Z3382⟩,⟨⟨Z500,(R (R Z4785 u76 76) u90 90),Z500,Z500⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5483 u45 45),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 Z2430 127),(R (R Z6856 u4 4) u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3644⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R (R Z5656 u38 38) u48 48),Z1646,Z1646⟩,⟨Z2661,Z7202,Z2661,Z2661⟩,(R Z3939 u107 107)⟩,⟨⟨Z969,(R Z5215 u48 48),Z969,Z969⟩,⟨Z1850,(R Z5845 u48 48),Z1850,Z1850⟩,⟨(R u121 Z2953 121),(R Z7689 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4300 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z5256,Z1075,Z1075⟩,⟨Z1914,(R Z6130 u28 28),Z1914,Z1914⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7752 u28 28) u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4628 u45 45),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5388 u90 90) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6789 u4 4) u68 68),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3472⟩,⟨⟨Z626,(R (R Z4829 u76 76) u107 107),Z626,Z626⟩,⟨(R Z1498 u125 125),(R Z5525 u48 48),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2535 121),Z6918,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨Z811,(R Z4977 u14 14),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2748,Z7309,Z2748,Z2748⟩,(R (R Z4006 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4379 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R Z5293 u48 48),Z1109,Z1109⟩,⟨(R Z1974 u110 110),(R (R Z6724 u4 4) u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3206 126),(R Z7825 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4686,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5422 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2250,(R (R Z6813 u4 4) u68 68),Z2250,Z2250⟩,Z3531⟩,⟨⟨Z684,(R (R Z4871 u76 76) u107 107),Z684,Z684⟩,⟨(R Z1579 u63 63),Z5582,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2589,(R Z7020 u52 52),Z2589,Z2589⟩,Z3809⟩,⟨⟨Z859,(R (R Z5007 u14 14) u38 38),Z859,Z859⟩,⟨(R Z1763 u106 106),(R Z5745 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u126 Z2818 126),Z7514,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4060 u14 14) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4447,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z5323 u90 90),Z1129,Z1129⟩,⟨(R u71 Z2018 71),(R (R Z6742 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R u65 Z428 65),(R (R Z4749 u14 14) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5455 u38 38) u107 107),Z1373,Z1373⟩,⟨Z2336,(R (R (R Z6837 u4 4) u52 52) u68 68),Z2336,Z2336⟩,Z3596⟩,⟨⟨(R u7 Z716 7),(R Z4925 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5626 u45 45),Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R Z7129 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5194 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5819 u45 45) u48 48),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7603 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨Z294,Z4506,Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R Z5355 u45 45) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R (R Z6758 u4 4) u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3388⟩,⟨⟨Z519,(R (R (R Z4790 u76 76) u90 90) u107 107),Z519,Z519⟩,⟨Z1447,(R Z5489 u48 48),Z1447,Z1447⟩,⟨(R u127 Z2441 127),(R (R Z6863 u4 4) u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3656⟩,⟨⟨Z758,(R (R Z4947 u14 14) u90 90),Z758,Z758⟩,⟨(R Z1656 u128 128),(R Z5661 u38 38),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2665,Z7245,Z2665,Z2665⟩,(R (R Z3975 u14 14) u76 76)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z5223,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1861,Z5864,Z1861,Z1861⟩,⟨(R u121 Z2961 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4258 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4271 u38 38) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z5235,Z1051,Z1051⟩,⟨(R Z1870 u68 68),(R (R Z5978 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7717,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4535 u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2083,(R (R Z6766 u4 4) u68 68),Z2083,Z2083⟩,Z3427⟩,⟨⟨(R Z545 u107 107),(R (R Z4795 u76 76) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5497,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2489,(R (R Z6868 u4 4) u68 68),Z2489,Z2489⟩,Z3689⟩,⟨⟨Z787,(R (R Z4955 u14 14) u38 38),Z787,Z787⟩,⟨(R u1 Z1672 1),(R Z5676 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2713 u120 120),(R Z7252 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z5277 u45 45) u107 107),Z1088,Z1088⟩,⟨Z1951,(R (R Z6562 u28 28) u52 52),Z1951,Z1951⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7764 u28 28) u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4644 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R (R Z5395 u45 45) u90 90),Z1235,Z1235⟩,⟨Z2202,(R (R (R Z6796 u4 4) u28 28) u68 68),Z2202,Z2202⟩,Z3510⟩,⟨⟨Z635,(R (R Z4838 u38 38) u76 76),Z635,Z635⟩,⟨(R u126 Z1541 126),(R (R Z5551 u45 45) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z6972 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩,⟨⟨(R u1 Z827 1),(R Z4989 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1739,(R (R Z5721 u38 38) u107 107),Z1739,Z1739⟩,⟨Z2761,(R Z7393 u52 52),Z2761,Z2761⟩,(R (R Z4022 u48 48) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4403,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,Z5301,Z1115,Z1115⟩,⟨(R u7 Z1984 7),(R (R Z6731 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4735 u14 14) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5435 u45 45),Z1355,Z1355⟩,⟨(R u42 Z2258 42),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3568⟩,⟨⟨Z695,(R (R Z4878 u45 45) u76 76),Z695,Z695⟩,⟨(R u127 Z1586 127),Z5592,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2607,Z7049,Z2607,Z2607⟩,Z3829⟩,⟨⟨(R u20 Z879 20),(R (R Z5030 u14 14) u45 45),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1773,(R (R Z5792 u45 45) u107 107),Z1773,Z1773⟩,⟨(R u56 Z2829 56),(R (R Z7529 u28 28) u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4071 u14 14)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4471 u38 38),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1143 7),(R Z5336 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R (R Z6747 u4 4) u68 68),Z2030,Z2030⟩,Z3341⟩,⟨⟨(R u42 Z456 42),(R (R Z4775 u76 76) u107 107),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1390,(R (R Z5474 u48 48) u107 107),Z1390,Z1390⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3614⟩,⟨⟨(R u7 Z725 7),(R Z4932 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R Z5633 u48 48),Z1633,Z1633⟩,⟨Z2646,(R Z7136 u28 28),Z2646,Z2646⟩,Z3866⟩,⟨⟨Z954,(R (R Z5200 u45 45) u90 90),Z954,Z954⟩,⟨Z1829,(R Z5828 u45 45),Z1829,Z1829⟩,⟨(R u57 Z2945 57),Z7637,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4211 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4284 u45 45) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1062,Z5241,Z1062,Z1062⟩,⟨Z1899,(R (R Z5998 u4 4) u68 68),Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z7737 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4594 u48 48) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R (R Z5369 u38 38) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),(R (R Z6779 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨Z559,(R (R Z4805 u45 45) u76 76),Z559,Z559⟩,⟨Z1484,Z5509,Z1484,Z1484⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R (R Z6876 u4 4) u52 52) u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3713⟩,⟨⟨Z799,(R Z4960 u14 14),Z799,Z799⟩,⟨(R u65 Z1692 65),(R Z5682 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7256 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5283 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1957,(R (R Z6715 u4 4) u68 68),Z1957,Z1957⟩,⟨Z3106,(R Z7792 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z337 7),(R Z4655 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R (R Z5401 u48 48) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2209,(R (R Z6802 u4 4) u68 68),Z2209,Z2209⟩,Z3519⟩,⟨⟨Z647,(R Z4845 u76 76),Z647,Z647⟩,⟨Z1553,(R Z5561 u45 45),Z1553,Z1553⟩,⟨Z2556,(R Z6982 u28 28),Z2556,Z2556⟩,Z3784⟩,⟨⟨(R u65 Z845 65),(R (R Z4995 u14 14) u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1751,(R (R Z5728 u38 38) u45 45),Z1751,Z1751⟩,⟨(R Z2770 u125 125),Z7497,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4427 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5315 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R (R Z6735 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4740 u14 14) u38 38) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z5443 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6825 u4 4) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3575⟩,⟨⟨(R Z703 u110 110),(R (R Z4887 u48 48) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1591,(R (R Z5601 u38 38) u48 48),Z1591,Z1591⟩,⟨Z2612,Z7088,Z2612,Z2612⟩,Z3835⟩,⟨⟨Z897,(R (R Z5037 u14 14) u48 48),Z897,Z897⟩,⟨Z1791,(R (R Z5800 u48 48) u107 107),Z1791,Z1791⟩,⟨(R u127 Z2865 127),Z7584,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R (R Z4088 u14 14) u107 107)⟩⟩,⟨⟨⟨Z287,(R Z4480 u107 107),Z287,Z287⟩,⟨(R u7 Z1149 7),(R (R Z5345 u48 48) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,(R (R Z6751 u4 4) u68 68),Z2057,Z2057⟩,Z3376⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4780 u76 76),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1427,(R Z5479 u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z6847 u4 4) u28 28) u68 68),(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3619⟩,⟨⟨(R u71 Z740 71),(R (R Z4939 u14 14) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5648,Z1640,Z1640⟩,⟨Z2656,(R Z7168 u52 52),Z2656,Z2656⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z966 u84 84),Z5209,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,(R Z5839 u48 48),Z1845,Z1845⟩,⟨(R u121 Z2949 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4297 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5250 u45 45),Z1072,Z1072⟩,⟨Z1905,(R (R Z6014 u4 4) u68 68),Z1905,Z1905⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7749 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4614 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5384 u90 90) u107 107),Z1210,Z1210⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6785 u4 4) u68 68),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3469⟩,⟨⟨(R Z620 u14 14),(R (R Z4817 u76 76) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1495 u125 125),(R Z5521 u38 38),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2509 57),(R (R (R Z6881 u4 4) u52 52) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨(R Z806 u76 76),(R (R Z4968 u14 14) u38 38),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5689 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7279,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4370,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,(R Z5288 u45 45),Z1106,Z1106⟩,⟨Z1969,(R (R Z6720 u4 4) u68 68),Z1969,Z1969⟩,⟨(R Z3119 u128 128),(R Z7815 u52 52),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4666 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5408 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2244 42),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3527⟩,⟨⟨Z680,(R (R (R Z4868 u45 45) u76 76) u107 107),Z680,Z680⟩,⟨Z1558,(R Z5568 u48 48),Z1558,Z1558⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6996 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5004 u14 14) u38 38) u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1760 u106 106),(R (R Z5734 u38 38) u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u126 Z2807 126),(R Z7510 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4055 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4439 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R (R Z5320 u48 48) u90 90),Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R (R Z6739 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R (R Z4745 u14 14) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,Z5448,Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6832 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R (R Z4921 u14 14) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),(R (R Z5618 u48 48) u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2632,(R Z7108 u28 28),Z2632,Z2632⟩,Z3854⟩,⟨⟨(R Z913 u84 84),(R Z5049 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1814,(R Z5809 u107 107),Z1814,Z1814⟩,⟨(R Z2874 u120 120),(R Z7593 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4099 u14 14)⟩⟩,⟨⟨⟨Z291,(R Z4486 u48 48),Z291,Z291⟩,⟨(R u71 Z1165 71),(R Z5350 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R (R Z6755 u4 4) u68 68),Z2069,Z2069⟩,Z3384⟩,⟨⟨Z503,(R (R Z4786 u76 76) u90 90),Z503,Z503⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5484 u45 45),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2431,(R (R Z6858 u4 4) u68 68),Z2431,Z2431⟩,Z3645⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5657 u38 38),Z1649,Z1649⟩,⟨Z2662,Z7204,Z2662,Z2662⟩,Z3955⟩,⟨⟨(R u20 Z971 20),Z5216,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1855,(R Z5848 u48 48),Z1855,Z1855⟩,⟨(R u121 Z2955 121),(R Z7690 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4306 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5259 u38 38) u107 107),Z1076,Z1076⟩,⟨Z1919,Z6370,Z1919,Z1919⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7759 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4631 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5390 u45 45) u48 48) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R (R Z6791 u4 4) u52 52) u68 68),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3501⟩,⟨⟨Z628,(R (R Z4830 u45 45) u76 76),Z628,Z628⟩,⟨(R Z1499 u125 125),Z5526,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2538 121),Z6919,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),(R Z4979 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5703,Z1712,Z1712⟩,⟨Z2749,Z7332,Z2749,Z2749⟩,(R (R Z4007 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4391 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R Z5294 u48 48),Z1110,Z1110⟩,⟨(R Z1975 u110 110),(R (R Z6725 u4 4) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7828 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4695,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5423 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2251,(R (R Z6814 u4 4) u68 68),Z2251,Z2251⟩,Z3534⟩,⟨⟨Z686,(R (R Z4872 u76 76) u107 107),Z686,Z686⟩,⟨Z1580,(R Z5587 u38 38),Z1580,Z1580⟩,⟨Z2598,(R Z7032 u52 52),Z2598,Z2598⟩,Z3823⟩,⟨⟨Z864,(R (R (R Z5021 u14 14) u45 45) u107 107),Z864,Z864⟩,⟨(R Z1764 u106 106),(R Z5748 u38 38),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2821 u120 120),Z7515,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4450,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5325 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),(R (R Z6743 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333⟩,⟨⟨(R u65 Z430 65),(R (R Z4768 u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R Z5456 u38 38) u45 45),Z1376,Z1376⟩,⟨Z2339,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2339,Z2339⟩,Z3609⟩,⟨⟨(R u7 Z719 7),(R (R Z4926 u14 14) u38 38),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5627 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),(R Z7130 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩,⟨⟨Z917,(R Z5195 u90 90),Z917,Z917⟩,⟨Z1818,(R (R Z5821 u45 45) u48 48),Z1818,Z1818⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7616 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z295,Z4508,Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5356 u48 48) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R (R Z6759 u4 4) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3390⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4791 u45 45) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R Z5490 u48 48),Z1461,Z1461⟩,⟨(R u127 Z2443 127),(R (R Z6864 u4 4) u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3658⟩,⟨⟨Z775,(R (R Z4948 u14 14) u90 90),Z775,Z775⟩,⟨(R Z1657 u128 128),(R (R Z5672 u45 45) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2694,(R Z7248 u28 28),Z2694,Z2694⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨Z1023,(R Z5224 u38 38),Z1023,Z1023⟩,⟨(R Z1866 u68 68),(R (R Z5954 u4 4) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u121 Z2962 121),Z7698,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4278 u90 90) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1053,(R Z5236 u38 38),Z1053,Z1053⟩,⟨Z1871,(R (R Z5982 u4 4) u68 68),Z1871,Z1871⟩,⟨Z3018,(R Z7728 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R Z4539 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1191 56),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6768 u4 4) u68 68),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3430⟩,⟨⟨Z547,(R (R Z4797 u76 76) u90 90),Z547,Z547⟩,⟨(R Z1473 u61 61),Z5499,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2498,(R (R Z6870 u4 4) u68 68),Z2498,Z2498⟩,Z3696⟩,⟨⟨Z788,(R (R Z4957 u14 14) u107 107),Z788,Z788⟩,⟨(R u1 Z1674 1),(R Z5678 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7253 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z3987 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5278 u48 48) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1953,(R Z6694 u52 52),Z1953,Z1953⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7765 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4650 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),(R (R Z5397 u48 48) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R (R Z6798 u4 4) u68 68),Z2204,Z2204⟩,Z3512⟩,⟨⟨Z641,(R (R Z4840 u76 76) u107 107),Z641,Z641⟩,⟨(R u126 Z1542 126),(R (R Z5552 u48 48) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩,⟨⟨(R u1 Z830 1),(R (R Z4991 u14 14) u38 38),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1741,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1741,Z1741⟩,⟨(R Z2766 u125 125),(R (R Z7451 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4407,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,Z5305,Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R (R Z6732 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z4736 u14 14) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5436 u48 48),Z1358,Z1358⟩,⟨Z2262,(R (R Z6821 u4 4) u68 68),Z2262,Z2262⟩,Z3570⟩,⟨⟨(R Z700 u110 110),(R (R Z4879 u45 45) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1588 127),Z5593,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2608,(R Z7051 u52 52),Z2608,Z2608⟩,Z3830⟩,⟨⟨Z881,(R (R Z5031 u14 14) u45 45),Z881,Z881⟩,⟨Z1779,(R (R Z5794 u45 45) u107 107),Z1779,Z1779⟩,⟨(R u56 Z2831 56),(R Z7562 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4074 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4477 u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1145 7),(R Z5340 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2036 56),(R (R Z6748 u4 4) u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3372⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4776 u45 45) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨Z2401,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2401,Z2401⟩,Z3615⟩,⟨⟨(R u71 Z733 71),(R Z4935 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,(R Z5634 u48 48),Z1635,Z1635⟩,⟨Z2649,(R Z7150 u52 52),Z2649,Z2649⟩,Z3868⟩,⟨⟨Z958,(R (R Z5201 u48 48) u90 90),Z958,Z958⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5830 u45 45),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u57 Z2946 57),Z7639,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4286 u48 48) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1064,Z5245,Z1064,Z1064⟩,⟨Z1900,(R (R Z6002 u4 4) u68 68),Z1900,Z1900⟩,⟨(R u57 Z3032 57),(R Z7738 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4598 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1199 20),(R (R Z5371 u38 38) u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2128 121),(R (R Z6780 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨(R Z569 u28 28),(R (R Z4806 u48 48) u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1485,(R Z5510 u38 38),Z1485,Z1485⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6878 u4 4) u68 68),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3715⟩,⟨⟨Z800,(R Z4961 u14 14),Z800,Z800⟩,⟨(R u65 Z1694 65),(R Z5683 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,Z7258,Z2719,Z2719⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4351,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5285 u45 45) u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1962,(R (R Z6717 u4 4) u68 68),Z1962,Z1962⟩,⟨Z3107,(R Z7801 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z338 7),(R Z4658 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5403 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,(R (R Z6803 u4 4) u68 68),Z2212,Z2212⟩,Z3521⟩,⟨⟨Z649,(R Z4847 u76 76),Z649,Z649⟩,⟨Z1554,(R Z5564 u45 45),Z1554,Z1554⟩,⟨Z2560,Z6988,Z2560,Z2560⟩,Z3786⟩,⟨⟨(R u65 Z847 65),(R Z4996 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,(R (R Z5730 u38 38) u45 45),Z1754,Z1754⟩,⟨(R Z2771 u125 125),Z7501,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4434 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R (R Z5316 u38 38) u90 90),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R Z6736 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5445 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z6827 u4 4) u52 52) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3578⟩,⟨⟨(R Z704 u110 110),(R Z4889 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1592 127),(R Z5603 u38 38),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2613,Z7091,Z2613,Z2613⟩,Z3837⟩,⟨⟨Z909,(R (R Z5038 u14 14) u48 48),Z909,Z909⟩,⟨Z1794,(R Z5802 u107 107),Z1794,Z1794⟩,⟨(R u127 Z2866 127),(R Z7586 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4091 u14 14) u45 45)⟩⟩,⟨⟨⟨Z288,(R Z4481 u45 45),Z288,Z288⟩,⟨(R u71 Z1158 71),(R Z5346 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,(R (R Z6752 u4 4) u68 68),Z2058,Z2058⟩,Z3378⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4782 u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5481 u45 45) u48 48),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2426 u48 48) u63 63),(R (R Z6849 u4 4) u68 68),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3620⟩,⟨⟨(R u71 Z742 71),(R (R Z4940 u14 14) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,(R (R Z5654 u38 38) u107 107),Z1643,Z1643⟩,⟨Z2657,(R Z7170 u52 52),Z2657,Z2657⟩,Z3907⟩,⟨⟨(R Z967 u84 84),(R Z5213 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1846,(R Z5841 u48 48),Z1846,Z1846⟩,⟨(R u121 Z2951 121),(R Z7683 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4298 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1073,(R Z5251 u48 48),Z1073,Z1073⟩,⟨Z1908,(R (R (R Z6022 u4 4) u52 52) u68 68),Z1908,Z1908⟩,⟨(R u121 Z3046 121),(R Z7750 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4615 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5385 u90 90) u107 107),Z1222,Z1222⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z6786 u4 4) u68 68),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3470⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4818 u45 45) u76 76),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1496 u125 125),(R Z5523 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),(R Z6907 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3750⟩,⟨⟨Z808,(R (R Z4971 u14 14) u45 45),Z808,Z808⟩,⟨(R u65 Z1701 65),(R Z5691 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7281 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4371,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R Z5290 u45 45),Z1107,Z1107⟩,⟨(R Z1971 u110 110),(R (R (R Z6721 u4 4) u28 28) u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3120 u128 128),(R Z7821 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4675,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R Z5410 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2245 42),(R (R Z6810 u4 4) u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3528⟩,⟨⟨Z681,(R (R (R Z4869 u48 48) u76 76) u107 107),Z681,Z681⟩,⟨Z1559,(R Z5570 u48 48),Z1559,Z1559⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6998 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R (R Z5736 u38 38) u48 48),Z1761,Z1761⟩,⟨(R u126 Z2815 126),(R Z7512 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4058 u14 14) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4442 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z5321 u90 90),Z1127,Z1127⟩,⟨(R u71 Z2013 71),(R (R Z6740 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),(R (R Z4746 u14 14) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z5450,Z1369,Z1369⟩,⟨Z2332,(R (R Z6834 u4 4) u68 68),Z2332,Z2332⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R Z4922 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),(R Z5623 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2633,(R Z7118 u28 28),Z2633,Z2633⟩,Z3858⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5052 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),(R (R Z5817 u45 45) u48 48),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2888 56),(R Z7594 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4107 u14 14)⟩⟩,⟨⟨⟨Z292,(R Z4488 u48 48),Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5352 u38 38) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,(R (R Z6756 u4 4) u68 68),Z2071,Z2071⟩,Z3385⟩,⟨⟨Z514,(R (R Z4787 u76 76) u90 90),Z514,Z514⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5486 u45 45),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 Z2435 127),(R (R Z6859 u4 4) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3647⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4945 u14 14) u48 48) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),(R Z5658 u38 38),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2663,Z7216,Z2663,Z2663⟩,(R (R Z3973 u14 14) u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5217,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨(R u121 Z2956 121),(R Z7692 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4307 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R Z5260 u38 38) u45 45),Z1077,Z1077⟩,⟨Z1920,(R Z6394 u52 52),Z1920,Z1920⟩,⟨(R u121 Z3059 121),(R Z7760 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4632 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),(R (R Z5391 u45 45) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2194,(R (R Z6793 u4 4) u68 68),Z2194,Z2194⟩,Z3505⟩,⟨⟨Z629,(R Z4832 u76 76),Z629,Z629⟩,⟨(R u126 Z1530 126),Z5530,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2541 121),Z6921,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨(R u1 Z817 1),(R (R Z4980 u14 14) u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 Z1720 42),(R (R (R Z5717 u38 38) u45 45) u107 107),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2755,(R Z7341 u52 52),Z2755,Z2755⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z5296 u48 48),Z1112,Z1112⟩,⟨(R Z1976 u110 110),(R (R Z6726 u4 4) u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7840 u52 52),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4703,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5424 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2252,(R (R Z6815 u4 4) u68 68),Z2252,Z2252⟩,Z3563⟩,⟨⟨Z689,(R (R Z4874 u76 76) u107 107),Z689,Z689⟩,⟨Z1581,(R Z5589 u107 107),Z1581,Z1581⟩,⟨Z2599,(R Z7034 u52 52),Z2599,Z2599⟩,Z3826⟩,⟨⟨Z873,(R (R Z5023 u14 14) u107 107),Z873,Z873⟩,⟨Z1765,(R (R (R Z5789 u45 45) u48 48) u107 107),Z1765,Z1765⟩,⟨Z2825,Z7516,Z2825,Z2825⟩,(R Z4064 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4451,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5328 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),(R (R Z6744 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3335⟩,⟨⟨(R u65 Z431 65),(R Z4769 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R Z5457 u38 38) u48 48),Z1378,Z1378⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3610⟩,⟨⟨(R u7 Z720 7),(R (R Z4929 u14 14) u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5628 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2640,(R Z7132 u28 28),Z2640,Z2640⟩,Z3862⟩,⟨⟨(R u20 Z922 20),(R Z5196 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1819,(R Z5823 u45 45),Z1819,Z1819⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7628 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z4195⟩⟩,⟨⟨⟨Z296,(R (R Z4518 u38 38) u107 107),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5357 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),(R (R Z6760 u4 4) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3422⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4792 u48 48) u76 76) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5492 u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R (R Z6865 u4 4) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3661⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4950 u14 14) u90 90),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1658 u128 128),(R (R Z5673 u48 48) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2695,(R Z7249 u28 28),Z2695,Z2695⟩,(R Z3982 u76 76)⟩,⟨⟨Z1032,(R Z5226 u107 107),Z1032,Z1032⟩,⟨(R Z1867 u68 68),(R (R Z5958 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u121 Z2963 121),Z7714,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4262 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29615 ok29615)
