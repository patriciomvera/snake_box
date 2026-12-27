import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s34307 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 972868784883023904) (lf 90117)) (node (lf 94569074278532) (lf 981879282806915112) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695945) (lf 9150566950839874437184) (lf 1695945) (lf 1695945)) (node (lf 15504007335) (lf 909828288926007304) (lf 15504007335) (lf 15504007335))) (node (node (lf 42334217805837) (lf 918820090991050763) (lf 7969903257133114802212) (lf 42334217805837)) (node (lf 97318390292621) (lf 123152013983784) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 15033204832) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 882782497342226444) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013723795) (lf 981886982677020730) (lf 1071984267011932264) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 864793387331960884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1744981) (lf 1103473179177041956) (lf 1744981) (lf 1744981)) (node (lf 9187586568371679461560) (lf 7453223277486374420500) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914386186389) (lf 774704904525938716) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691405471) (lf 116560447045686) (lf 106115691405471) (lf 106115691405471)) (node (lf 122060489244826) (lf 666607513789169672) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227941) (lf 6272640665065582018582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3490145) (lf 127555697704992) (lf 1335443)) (node (lf 127005875364007) (lf 837769590141796392) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532530700077006856) (lf 954873078876897352) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258185) (lf 8191264170624869285896) (lf 7047258185) (lf 7047258185))) (node (node (lf 7526974222789667537028) (lf 123154631229480) (lf 7453340380972290916390) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1116987273641361452) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 1007667) (lf 8560081960708442816524) (lf 1007667) (lf 1007667))) (node (node (lf 116558232961156) (lf 109960491728968) (lf 8560289157077627813956) (lf 116558232961156)) (node (lf 105015642841255) (lf 12885426228) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 1103492970789290026) (lf 1777875) (lf 1777875)) (node (lf 3195139) (lf 7453277320681902964756) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 8486367067296275890234) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 828744803935240200) (lf 14967070879) (lf 14967070879)) (node (lf 3440941) (lf 7453340372176197894166) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 1071967769371164704) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 900825483422728232) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119310502109321) (lf 8486457149184428113996) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960227) (lf 828743704692031500) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695883) (lf 1008900880973791243) (lf 855785096081817648) (lf 1695883)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 5436465225) (lf 1103473178103300116) (lf 5436465225) (lf 5436465225)) (node (lf 991349) (lf 828744804740546580) (lf 991349) (lf 991349))) (node (node (lf 5972959241) (lf 1008926169741606923) (lf 5972959241) (lf 5972959241)) (node (lf 16644571321) (lf 1035944469373550644) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 127555697811560) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 8560172037099036901396) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293661) (lf 105563585773596) (lf 53330676293661) (lf 53330676293661)) (node (lf 1614019) (lf 116560715481146) (lf 1614019) (lf 1614019)) (node (lf 140752589668568) (lf 101164196823048) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522871) (lf 972862187813208090) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9664798852) (lf 3441021) (lf 7969759141945038684196) (lf 9664798852)) (node (lf 12550758563) (lf 981896874993221672) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1008922871475208276) (lf 14698520779) (lf 14698520779)) (node (lf 892973) (lf 7969669056758351577100) (lf 892973) (lf 892973))) (node (node (lf 9731940489) (lf 425991) (lf 972881985465417790) (lf 9731940489)) (node (lf 97318457409680) (lf 116559775957036) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 1103509462121775126) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 765693303332274196) (lf 2039929) (lf 2039929))) (node (node (lf 6862900449933387776138) (lf 16644137080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622493385) (lf 1103509466550960216) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490073) (lf 7969687076654419230742) (lf 3490073) (lf 3490073))) (node (node (lf 15235080355) (lf 9150566931048665137180) (lf 15235080355) (lf 15235080355)) (node (lf 112713432342723) (lf 900825485301841984) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280612) (lf 7453232278088559411208) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 7674755346455666966554) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 101166881308704) (lf 155659)) (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 1892559) (lf 9150593972437638709312) (lf 1892559) (lf 1892559)) (node (lf 9076870068535266394278) (lf 1044936277747367944) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 8560262117887677497380) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 126450683117608) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 15435874404) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047094321) (lf 828752500785184780) (lf 7047094321) (lf 7047094321))) (node (node (lf 7748434236364146507923) (lf 1035930178205564986) (lf 8191264200311683235902) (lf 7748434236364146507923)) (node (lf 11437512784544503578662) (lf 1008908577555300404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308436063486623764) (lf 1103489671851704356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915397509228) (lf 6494001592850987663380) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 103364630364300) (lf 837755296490618908) (lf 103364630364300) (lf 103364630364300)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7453250300183650320406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3391845) (lf 972881979022753824) (lf 1089541)) (node (lf 126456052433063) (lf 1008906378532012072) (lf 126456052433063) (lf 126456052433063)) (node (lf 15638012101) (lf 981894676641169480) (lf 15638012101) (lf 15638012101)) (node (lf 57731139051561) (lf 8191291192222633558024) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 139275) (lf 94561490010123) (lf 7969903258232626429990) (lf 139275)) (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1103463281961631756) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 972878683977744396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282159251) (lf 981896878281670732) (lf 8560262138778398425162) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 1008916274136809524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967054487) (lf 101166881923120) (lf 14967054487) (lf 14967054487)) (node (lf 3318163) (lf 855785094202769428) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 7822257242551085383708) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744825) (lf 8265042167208377647162) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018337) (lf 7969669054559328321544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 8191264178321450680342) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 1044953867785797664) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 1008911876090232872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 8486511192379956658252) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040878283) (lf 7674512144379207122956) (lf 16040878283) (lf 16040878283))) (node (node (lf 927837191354318986) (lf 1116987274916986924) (lf 999900284157935664) (lf 927837191354318986)) (node (lf 3288719401) (lf 105564659515436) (lf 3288719401) (lf 3288719401)) (node (lf 6510223433) (lf 1103492969312894996) (lf 6510223433) (lf 6510223433)) (node (lf 2040053) (lf 7969669061156398088212) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 14630469643) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 119853479051316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385289) (lf 1103509464806129726) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 8560199058696801173524) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 900805694092541980) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663171) (lf 9150566947541339553850) (lf 1663171) (lf 1663171)) (node (lf 6913040483) (lf 972852292208558088) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 7453232287984164061210) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13422952585) (lf 3383707) (lf 7969786163542802956324) (lf 13422952585)) (node (lf 26941055131661) (lf 1117004865827602472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1117009263874310228) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 6272586616372495335436) (lf 1941709) (lf 1941709))) (node (node (lf 14026940553) (lf 918834388870463542) (lf 936856486981271620) (lf 14026940553)) (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1103509462390210586) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 882786895388737556) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8043618172539877081226) (lf 837755296490520604) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 1117015867454554312) (lf 5460866824533992112136) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293467) (lf 909809593067241494) (lf 3293467) (lf 3293467))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 8781587012478017601562) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 1044931877552914464) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 105557411659816) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 9150620994035402981440) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 8560145008904202862600) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 95118293082253) (lf 10469212171) (lf 7674638259462424887334) (lf 95118293082253)) (node (lf 130303739076749) (lf 15435874344) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697860) (lf 134705744666728) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657385142991847472) (lf 8560036924712169029644) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 5704491029) (lf 918839882200645643) (lf 8191327250706466537534) (lf 5704491029)) (node (lf 101717107957927) (lf 900825483422728244) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 1103512761596231716) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 7453232284685629177876) (lf 2007277) (lf 2007277))) (node (node (lf 2214846491) (lf 981870486713958428) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299262110) (lf 126456051843126) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1576312652513787934) (lf 7674512142180183867400) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3457321) (lf 7969786155846221561878) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3539301) (lf 936856480001851424) (lf 4630585349)) (node (lf 57727112241189) (lf 12214255656) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399305) (lf 123158724870216) (lf 14027399305) (lf 14027399305)) (node (lf 66527500509225) (lf 8560289124092278980616) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647215) (lf 837764098019508268) (lf 828759099868315690) (lf 647215)) (node (lf 7449600047) (lf 100067101294636) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 882782501033508876) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 8560145011103226118156) (lf 2007219) (lf 2007219))) (node (node (lf 1543675913) (lf 981901273039798283) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 954875276826345524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 1103500667773452336) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 1044936278552674324) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459926) (lf 9150422815860589019164) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194305118384) (lf 8265060181606887161914) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457315872) (lf 7231817306008113594376) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375413) (lf 8560262110191096102934) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 6494001601647080685604) (lf 7231862348606289805445)) (node (lf 10994520702000933650442) (lf 12885426216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 1117004865827799116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248842) (lf 8781316788803793485836) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288473613) (lf 105557411659787) (lf 8560145030894435418160) (lf 3288473613)) (node (lf 4362477613) (lf 109962706092076) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 1103500665894404116) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 6125012668180596998164) (lf 8121147447) (lf 8121147447))) (node (node (lf 102815008792731) (lf 15033171979) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1117015860944044084) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120967257) (lf 1103500669115629636) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 8560226080294565445652) (lf 3293455) (lf 3293455))) (node (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 9150593969139103825978) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 6493992579054663139336) (lf 15504007331) (lf 15504007331)) (node (lf 3244351) (lf 7453277323980437848090) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 774704900767711243) (lf 909828290805055524) (lf 221195)) (node (lf 26941055082509) (lf 116554944118824) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1008926170010091610) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 7969687071156861091852) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 100064887078966) (lf 936859785516154954) (lf 1543675923)) (node (lf 12550856883) (lf 126455380754476) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 96765278027808) (lf 14698586323) (lf 14698586323)) (node (lf 136905775456441) (lf 999880487445200916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 109963377180726) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844703002698) (lf 6272523563778688778248) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440925) (lf 6125057705276382412822) (lf 3440925) (lf 3440925))) (node (node (lf 55528357437477) (lf 126454307012636) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 8043735284817523802176) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257891) (lf 7969759126551875895304) (lf 15638257891) (lf 15638257891)) (node (lf 3342667) (lf 909817289648668704) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 111063023042592) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 123151745187880) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 8265060189303468556360) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274537) (lf 8191237149027105013768) (lf 7047274537) (lf 7047274537))) (node (node (lf 112710479093893) (lf 102263909990440) (lf 936849888703545382) (lf 112710479093893)) (node (lf 8707709976289488486540) (lf 864785690750517292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027648652) (lf 1103473177297993736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974931) (lf 828759097855049740) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 954873081494143048) (lf 7969930296323065118788) (lf 117108525670533)) (node (lf 135802505339063) (lf 1008911876090232884) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 1103509463195516966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018081) (lf 7453250299084138692628) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 10469408796) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7822284280641524072506) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 6051207670890045292552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 936849887629803542) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 936859778536783904) (lf 2483200005)) (node (lf 26940786647049) (lf 1008908577555300392) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013061) (lf 126457259802696) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638249672) (lf 6051198665889813790732) (lf 15638249672) (lf 15638249672))) (node (node (lf 1433745) (lf 954857684640038923) (lf 972878685991010346) (lf 1433745)) (node (lf 16040468655) (lf 102266124582956) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 1103509461450686476) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 5682272796012252938260) (lf 1859795) (lf 1859795))) (node (node (lf 5972877321) (lf 116554944118795) (lf 5972877321) (lf 5972877321)) (node (lf 136352328261814) (lf 13690830900) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716375) (lf 104465953677374) (lf 16577716375) (lf 16577716375)) (node (lf 3211529) (lf 8560145015501272629268) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 8265006121918684200988) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119024) (lf 8043735281518988918842) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345490641) (lf 8559982879317617229832) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 101165404782618) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7969741127546529169444) (lf 1122313)) (node (lf 11611234467) (lf 1035937872303685672) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 136353133035596) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857051963562) (lf 6272568601973985820684) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957257) (lf 116557561364532) (lf 8560226095687728234544) (lf 5435957257)) (node (lf 106114751783085) (lf 9150503889449974857772) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 1103512760522489876) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 7453178241490100633620) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 1138788) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221098) (lf 819252) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16711885013) (lf 972891876976427088) (lf 16711885013) (lf 16711885013)) (node (lf 3227927) (lf 8781623037976501747732) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 126456320278586) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971941) (lf 7969732104954111623176) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 972878684917268506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1269899) (lf 819740903416971292) (lf 1044936279626416164) (lf 1269899)) (node (lf 11068532857727317475340) (lf 1008926169741606952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124497688531386436) (lf 126458467762266) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131407076245678) (lf 747674506507845644) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 900822184887795723) (lf 1044949475108126800) (lf 10403094675)) (node (lf 12550824083) (lf 954863182198259764) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 134703730999328) (lf 1728707) (lf 1728707)) (node (lf 136904835801273) (lf 6493992585651732906004) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279039888305635340) (lf 1116978477548240924) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893667069982) (lf 8486421108292781178934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 7674476113383164837896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7453223278585886048278) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 837764092583575592) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284611965060) (lf 116561118134336) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407277777063) (lf 7969786148149640167432) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539277) (lf 792724797103849504) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 1044926379994693664) (lf 155653)) (node (lf 11544076450) (lf 1008900880973791272) (lf 11544076450) (lf 11544076450)) (node (lf 1892553) (lf 119859653066816) (lf 1892553) (lf 1892553)) (node (lf 16577847527) (lf 936849886690279432) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 918820095219302428) (lf 8560199067492894195748) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1035951066443415592) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 126458870415456) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726417) (lf 909804095509102604) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161207443) (lf 1008908580441292858) (lf 7453367415764194721854) (lf 14161207443)) (node (lf 1387172460461588500) (lf 900822184887795764) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 46734814781461) (lf 1103478676735262756) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007707) (lf 7674584206371291693076) (lf 1007707) (lf 1007707))) (node (node (lf 103914386137229) (lf 9150359765465805717532) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691372719) (lf 119858981978166) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489179290) (lf 6051198663690790535176) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309861) (lf 828753600967917590) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3514795) (lf 130854232637472) (lf 1597587)) (node (lf 100067236438178) (lf 918834384642424872) (lf 100067236438178) (lf 100067236438178)) (node (lf 99135754527527676485861384) (lf 9150539933640156676168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258153) (lf 8560199052099731406856) (lf 7047258153) (lf 7047258153))) (node (node (lf 7527046280383705464964) (lf 9328951336) (lf 8560145025396877279270) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 11543150636) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 1103496267042521096) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 13422911560) (lf 7969930299621600002122) (lf 954848892909928580)) (node (lf 105015642841239) (lf 918844280247222324) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564352151) (lf 909820591472197674) (lf 14564352151) (lf 14564352151)) (node (lf 3227907) (lf 7674638249566820237332) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 100066027552796) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 9150449853951027707962) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 7231799291609604079624) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 7453367393773962166294) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 972891874627551264) (lf 13221568645)) (node (lf 10920940888539839889416) (lf 918839882200645672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128106595131529) (lf 9150539935839179931724) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906660555) (lf 7010429357724455305228) (lf 15906660555) (lf 15906660555))) (node (node (lf 1433759) (lf 1008900883859898412) (lf 909828291610361904) (lf 1433759)) (node (lf 16040452263) (lf 864785693166534700) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1103478675661520916) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 7010438369321756573716) (lf 958565) (lf 958565))) (node (node (lf 1261056276323024916) (lf 1008926172627337306) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1531963) (lf 1117009263874179124) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 134705745166440) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 7674755343157132083220) (lf 3244301) (lf 3244301))) (node (node (lf 4362346513) (lf 7822320292945868685340) (lf 4362346513) (lf 4362346513)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668560) (lf 882780298318970888) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359035) (lf 828752501724708890) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576452) (lf 3473789) (lf 828759099465662500) (lf 109960827576452)) (node (lf 6862972516324592599178) (lf 1008918473160097832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 9150593983432754987092) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 693631310576697356) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 425995) (lf 1044939579503476798) (lf 11879456909)) (node (lf 105564995960976) (lf 9150566939844758159404) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 765696607303057434) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543863466164312) (lf 792714901499150356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043492070650799079562) (lf 774704900767809564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 837769592960401462) (lf 12953559227) (lf 12953559227)) (node (lf 136904298930389) (lf 1103512765085892696) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522841) (lf 738672804677025814) (lf 3522841) (lf 3522841))) (node (node (lf 12013887651) (lf 119857237147676) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853827) (lf 9150485886046581620800) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678058756990325784612) (lf 7674593206973476683784) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 7969903251635556663322) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 909823886718533664) (lf 286731)) (node (lf 11544076420) (lf 11543085096) (lf 11544076420) (lf 11544076420)) (node (lf 126457663258818) (lf 123158187999296) (lf 126457663258818) (lf 126457663258818)) (node (lf 1908841) (lf 1071957875511640072) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 1008892084880637963) (lf 7453250308979743342630) (lf 86321394720901)) (node (lf 103915728511117) (lf 136347495727144) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 16643981412) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479568) (lf 7453223273088327909388) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1220629) (lf 1116994971498381370) (lf 8560199081786545356862) (lf 1220629)) (node (lf 11437512784544503578646) (lf 102261292744756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 1103496268921569316) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 828753600833699860) (lf 2105589) (lf 2105589))) (node (node (lf 846763051944411276) (lf 864776894657495068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7084410014100092207262) (lf 1035927976699265078) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690034767) (lf 828743704423596040) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260711) (lf 828759098526138390) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3424613) (lf 999903577189629984) (lf 872488965)) (node (lf 1035927981531652258) (lf 100062269456424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495625) (lf 119860189937736) (lf 13490495625) (lf 13490495625)) (node (lf 8121032777) (lf 8560226073697495678984) (lf 8121032777) (lf 8121032777))) (node (node (lf 253969) (lf 94567328546860) (lf 7969930279830390702118) (lf 253969)) (node (lf 4228243499) (lf 8264961094718503436332) (lf 4228243499) (lf 4228243499)) (node (lf 1712335) (lf 1103472078054785036) (lf 1712335) (lf 1712335)) (node (lf 2023669) (lf 999900281742016524) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 1008918476045942860) (lf 8560262142076933308496) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 109957874253876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 1103489672657010736) (lf 2023641) (lf 2023641)) (node (lf 3416479) (lf 882806691967041556) (lf 3416479) (lf 3416479))) (node (node (lf 12819095703) (lf 8043618171436002656284) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 900822186766958650) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 8559964864919107715080) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8560199059796312801302) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 1071975465952673824) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 105559827677224) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 128107668906121) (lf 9150593979034708475980) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040878251) (lf 7969660049559096819724) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187857) (lf 11543085067) (lf 1044936280431722544) (lf 1187857)) (node (lf 4362477615) (lf 7527172396562072010796) (lf 4362477615) (lf 4362477615)) (node (lf 101553310987325458780586000) (lf 936830094205911060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 8559964871516177481748) (lf 2007253) (lf 2007253))) (node (node (lf 85231410240267290920763402) (lf 14630871130) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104749883086422042) (lf 1117012562409111604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120901717) (lf 1044939575409836094) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 8781559987581718446100) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 9150485866255372320796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1728707) (lf 119859250413626) (lf 1728707) (lf 1728707)) (node (lf 6778806339) (lf 1044909887320227848) (lf 6778806339) (lf 6778806339)) (node (lf 3506491) (lf 828755800259641370) (lf 3506491) (lf 3506491)))) (node (node (node (lf 109960827576452) (lf 85764591550471) (lf 8560081973902582349860) (lf 109960827576452)) (node (lf 24741897609229) (lf 13690830888) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 14227898452) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 828747003226963980) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 954863185889493046) (lf 972885284000301124) (lf 14027202705)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 134701180551200) (lf 5704933443) (lf 5704933443)) (node (lf 141303956300009) (lf 909808493555613716) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1286173) (lf 864776894657396764) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 7527136373262611120182) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 936831191234117654) (lf 3326235) (lf 3326235))) (node (node (lf 55528894275619) (lf 1035913683048103964) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111478853765) (lf 918839883811356736) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 828755799051681800) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 747687700647411744) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1071953475719790624) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 112155286732840) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 126456722931776) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498665) (lf 7453367386077380771848) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112710479126669) (lf 94560953106443) (lf 7969786164642314584102) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 16643981352) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 666607519896076296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657384043480219696) (lf 828755799320117260) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5704687637) (lf 954868679756480523) (lf 7674755369545411149892) (lf 5704687637)) (node (lf 101717107957911) (lf 918839882200645684) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 1103475378334548006) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 7674593213570546450452) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 1008892084880834588) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 136351656640566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1576312102422429726) (lf 7969660047360073564168) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3522857) (lf 855785094336987158) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3457383) (lf 972885277557686304) (lf 1409392645)) (node (lf 26940786663433) (lf 864793387331960872) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638143177) (lf 1117002666804543560) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915977) (lf 5534689831825006821388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723245044590002182) (lf 900814492802809900) (lf 7453277332776530870314) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 909804098797781004) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 7674755338759085572108) (lf 2023651) (lf 2023651))) (node (node (lf 5972877333) (lf 981901276328181844) (lf 5972877333) (lf 5972877333)) (node (lf 9076653868811560468630) (lf 112156897542196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967005335) (lf 1103509463866605616) (lf 14967005335) (lf 14967005335)) (node (lf 3547567) (lf 1071957876316946452) (lf 3547567) (lf 3547567))) (node (node (lf 53328528793629) (lf 102265050841116) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595545776) (lf 918836585276473402) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457250336) (lf 7453178234893030866952) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391797) (lf 738675003700281370) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3506553) (lf 828753601907441700) (lf 73735)) (node (lf 102816082665643) (lf 918844280247222312) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 13691027532) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723248810) (lf 5682272791614206427148) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957261) (lf 105562444922932) (lf 7969903263730184568880) (lf 5435957261)) (node (lf 4362477609) (lf 8265060173910305767468) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 972858891627593748) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 6272586620770541846548) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194837147) (lf 126453166162020) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 15033172020) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 1103509465208782916) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 8781587009179482718228) (lf 3326223) (lf 3326223))) (node (node (lf 2886000675) (lf 8043735265026314502172) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 828752500516749320) (lf 1859779) (lf 1859779)) (node (lf 3277119) (lf 7674638252865355120666) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 936849888569327652) (lf 352267)) (node (lf 59926403915789) (lf 1035944469373550632) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 9150593986731289870426) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648378493358686254) (lf 8559982881516640485388) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812111379) (lf 12214255627) (lf 972888582535184458) (lf 1812111379)) (node (lf 12282388643) (lf 136350985551916) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 16443179040) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185305) (lf 1044916484389994516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18143888187405) (lf 981870486713860124) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 7822338321638029361206) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696389844703002650) (lf 6493884492663606050824) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3473693) (lf 6272631657866327261206) (lf 3473693) (lf 3473693))) (node (node (lf 29139809902597) (lf 136349911810076) (lf 29139809902597) (lf 29139809902597)) (node (lf 918844288368394372) (lf 8265096213702441074752) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643239) (lf 828759097586614280) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440973) (lf 936838887815544864) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1204363) (lf 3342687) (lf 114361557975072) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 6711312424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 9150503904843137646664) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500754985) (lf 8560172030501967134728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552835717) (lf 116557561364520) (lf 972878685722574886) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 954857684640104492) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7453277316283856453644) (lf 974899) (lf 974899))) (node (node (lf 85771907383428) (lf 981894679258415176) (lf 8191291225207982391364) (lf 85771907383428)) (node (lf 101717107859607) (lf 105559827677236) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 1103512761730449446) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018049) (lf 7969759133148945661972) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 7084369465202851627036) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 8043645209526441345082) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 6124994647185017716744) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 972878684648833046) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 972888576092618784) (lf 4630814725)) (node (lf 57727649128485) (lf 102261292744744) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035269) (lf 136352864600136) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 6124985642184786214924) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 954857688331354156) (lf 1044936280029069354) (lf 1695889)) (node (lf 11745452199) (lf 7527136367765052981292) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1103512759985618956) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 675621310113693716) (lf 1859763) (lf 1859763))) (node (node (lf 2214764553) (lf 116557561495636) (lf 2214764553) (lf 2214764553)) (node (lf 136352328261814) (lf 981901273039798324) (lf 136352328261814) (lf 136352328261814)) (node (lf 2023575) (lf 134703329247300) (lf 2023575) (lf 2023575)) (node (lf 3227913) (lf 7453367392674450538516) (lf 3227913) (lf 3227913))) (node (node (lf 4362346525) (lf 864776897073512476) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620096901296) (lf 8265096210403906191418) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345441489) (lf 738665108095631368) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522869) (lf 855768595756744730) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2751602697) (lf 3375485) (lf 8560036937906308562980) (lf 2751602697)) (node (lf 12550774955) (lf 1117002666804314152) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 8265123246295321624660) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 6493929530858903093260) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 119856096297012) (lf 8560262124484747264048) (lf 3288604689)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322191048) (lf 134700240994326) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 7969687075554907602964) (lf 2023655) (lf 2023655))) (node (node (lf 120407194820755) (lf 15435874315) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 15435874356) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101272265) (lf 1103509466014089296) (lf 15101272265) (lf 15101272265)) (node (lf 3277079) (lf 6051225692985136201750) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 136351925076026) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 8560027915313891016712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7453340374375221149722) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1400971) (lf 837755301926486044) (lf 7453340379872779288612) (lf 1400971)) (node (lf 11068532859376786243596) (lf 119853479051304) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531386380) (lf 136354072559706) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449976913) (lf 765688905285763084) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013707411) (lf 900822189384204346) (lf 1044953873154637912) (lf 12013707411)) (node (lf 837769598262853778) (lf 1008906378532012084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728659) (lf 111058929401888) (lf 1728659) (lf 1728659)) (node (lf 9445854497302812360920) (lf 828752501322055700) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1279038238836817932) (lf 10469310492) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732412989545260630046) (lf 112162400469046) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 7969624018563054534664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 7674584207470803320854) (lf 3277089) (lf 3277089))) (node (node (lf 55528894275589) (lf 864785690750451752) (lf 55528894275589) (lf 55528894275589)) (node (lf 13893181635) (lf 8265123235300205346880) (lf 13893181635) (lf 13893181635)) (node (lf 16577798375) (lf 8560081958509419560968) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 101166210138144) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 882798990016725024) (lf 286725)) (node (lf 94569074278532) (lf 94564711235624) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695939) (lf 1008911876358930496) (lf 1695939) (lf 1695939)) (node (lf 16040911015) (lf 972878683709308936) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 954848888546885643) (lf 7969930278730879074340) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 1117015860944044072) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 136354475212896) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315726385) (lf 936825693675978764) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013756563) (lf 102261292744715) (lf 7674755366246876266558) (lf 12013756563)) (node (lf 1499191) (lf 954865381221548084) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 792723702625468452) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007675) (lf 7969732111551181389844) (lf 1007675) (lf 1007675))) (node (node (lf 86321998758028) (lf 94568469331996) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691372703) (lf 1008906378800791606) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410617757850) (lf 6124985639985762959368) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 7453232285785140805654) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3539297) (lf 909831583300042784) (lf 1597603)) (node (lf 126455515504802) (lf 954863182198259752) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027399365) (lf 116561655005256) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 8781559980984648679432) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980976582794) (lf 136348770959400) (lf 7674728331454972461094) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 6863008545114027376684) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 1103509461182251016) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 116558702747780) (lf 954875276826345483) (lf 8560226109981379395658) (lf 116558702747780)) (node (lf 100617327796375) (lf 954873077803057204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 1103509463463952426) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 7969786154746709934100) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 7084387479601361141788) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 105565599039546) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 7453160220494521352200) (lf 1843297) (lf 1843297)) (node (lf 3506477) (lf 7674755344256643710998) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 1044949469739221024) (lf 10000375941)) (node (lf 10920940892388331913224) (lf 954868679756480552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128107668971721) (lf 116561923440716) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906660523) (lf 7231790286609372577804) (lf 15906660523) (lf 15906660523))) (node (node (lf 1695903) (lf 94564711235595) (lf 936849889374634032) (lf 1695903)) (node (lf 16040583343) (lf 8486367059599694495788) (lf 16040583343) (lf 16040583343)) (node (lf 5436448841) (lf 134702523645972) (lf 5436448841) (lf 5436448841)) (node (lf 958549) (lf 7453160227091591118868) (lf 958549) (lf 958549))) (node (node (lf 1261056276323008520) (lf 119853479051275) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 34638576050203) (lf 14227767348) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 127555697860712) (lf 6510288981) (lf 6510288981)) (node (lf 3260685) (lf 7969903248337021779988) (lf 3260685) (lf 3260685))) (node (node (lf 6509830161) (lf 8043681221830785957916) (lf 6509830161) (lf 6509830161)) (node (lf 14161584323) (lf 981886980059775034) (lf 14161584323) (lf 14161584323)) (node (lf 140752589619408) (lf 909801896485847048) (lf 140752589619408) (lf 140752589619408)) (node (lf 3391803) (lf 7453223280784909303834) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960827576452) (lf 3506557) (lf 7453277329477995986980) (lf 109960827576452)) (node (lf 1417261) (lf 112156897542184) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 123159530176596) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 6051225687487578062860) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 1138740) (lf 1071961177267748926) (lf 14026940557)) (node (lf 105564995944592) (lf 119858310889516) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 101165405528090) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 101165002129428) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618172539944263818) (lf 85765396955164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 9150422830154240180278) (lf 12685107373) (lf 12685107373)) (node (lf 136903762026697) (lf 1103509466953613406) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 101165136347158) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 1008892085149630492) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 109964048269376) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 7969741112153366380552) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8560199061995336056858) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3391835) (lf 936845484885409824) (lf 286739)) (node (lf 1368103) (lf 100059182432296) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1116998268758032448) (lf 1646665) (lf 1646665)) (node (lf 7047274597) (lf 7453340364479616499720) (lf 7047274597) (lf 7047274597))) (node (node (lf 95117487743109) (lf 1008892087766876188) (lf 828759099599880230) (lf 95117487743109)) (node (lf 130304007577741) (lf 819240) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 136354877866086) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260479536) (lf 7969732107153134878732) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 29139004465171) (lf 12482723851) (lf 7969930293024530235454) (lf 29139004465171)) (node (lf 11437512780695877238806) (lf 1035930175722176564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486509076) (lf 1103500666968145956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105581) (lf 7010510426915794632724) (lf 2105581) (lf 2105581))) (node (node (lf 103364630315148) (lf 900805692213329948) (lf 103364630315148) (lf 103364630315148)) (node (lf 864796144299327662) (lf 1116992771199893558) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 12913153249393756454942) (lf 7010429355525432049672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 7453277321781414592534) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1044939574134423584) (lf 1409359877)) (node (lf 26940786663461) (lf 1035927976698888232) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564335817) (lf 1008916274405441608) (lf 14564335817) (lf 14564335817)) (node (lf 8121032745) (lf 8781587002582412951560) (lf 8121032745) (lf 8121032745))) (node (node (lf 385035) (lf 819749699509993516) (lf 8560226090190170095654) (lf 385035)) (node (lf 4228243495) (lf 819749696892747820) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 1103478675124649996) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 1044936278015803404) (lf 2007267) (lf 2007267))) (node (node (lf 100066162565266) (lf 112159514984524) (lf 8560289163674697580624) (lf 100066162565266)) (node (lf 9076653869361651925142) (lf 1117002666804314164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 1103492971191943216) (lf 1777815) (lf 1777815)) (node (lf 3449251) (lf 909828289731313684) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 8264979100320919928860) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 9150485882748046737466) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332287299617) (lf 693629111553441800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 8781559988681230073878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 1044957166320730144) (lf 13221666949)) (node (lf 10994520702001000833034) (lf 1035933474257109032) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8560262142083443753096) (lf 123158993305676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040681643) (lf 8191020978444014092300) (lf 16040681643) (lf 16040681643))) (node (node (lf 1140957193) (lf 100064886702132) (lf 7453340386469849055280) (lf 1140957193)) (node (lf 35737416605737) (lf 7822320301741961707564) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858317001) (lf 1103496267847827476) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 693635708623208468) (lf 2023543) (lf 2023543))) (node (node (lf 85232590831888008332066826) (lf 123152013983755) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105016045559963) (lf 14630469684) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 1103496271069052996) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7969930269934786052116) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 109961632350236) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 1008908577824047162) (lf 1859779) (lf 1859779)) (node (lf 1892579) (lf 6125057697579801018376) (lf 1892579) (lf 1892579)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 85764591550475) (lf 855785095276511268) (lf 1138699)) (node (lf 59926403964965) (lf 981901273039798312) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921869) (lf 126458065109076) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 7010456379322219577356) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248239752) (lf 981884783653765174) (lf 999906881764573252) (lf 936845489248239752)) (node (lf 3557187603) (lf 1116987273641754668) (lf 3557187603) (lf 3557187603)) (node (lf 5704933395) (lf 134701314785312) (lf 5704933395) (lf 5704933395)) (node (lf 141303956299993) (lf 936830091722489876) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 18143888236565) (lf 900805692213231644) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 864791190724673590) (lf 12684992669) (lf 12684992669)) (node (lf 52232909840411) (lf 630578716770140168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 972859988789952534) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 1116978477548732444) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 8486421113790339317824) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 7453250292487068925960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195211) (lf 792723697592205344) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 104465953177632) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 116553870114856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 136352327729216) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032807) (lf 7674728314962298044424) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552868493) (lf 94567328481320) (lf 8560081975002093977638) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 819749693805723692) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697804) (lf 134699301470216) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007735) (lf 7453250294686092181516) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 12885426187) (lf 7969903274725300846660) (lf 46732801187861)) (node (lf 105015777091751) (lf 954868679756480564) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070630109380) (lf 1103478676869480486) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1941693) (lf 7969741118750436147220) (lf 1941693) (lf 1941693))) (node (node (lf 4228128799) (lf 85768618278940) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 7379562422871689527354) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321435) (lf 8559955857719852957704) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 882806692101259286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 999906875724562464) (lf 2483134469)) (node (lf 57727649128487) (lf 900822184887795752) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270217) (lf 13422592072) (lf 14564270217) (lf 14564270217)) (node (lf 136355080093896) (lf 5682263784414951669772) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 918828887084204043) (lf 7969786166841337839658) (lf 1187979)) (node (lf 11879702695) (lf 837764095402262572) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 1103496267310956556) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 7969903243938975268876) (lf 2023635) (lf 2023635))) (node (node (lf 2214780937) (lf 1008922871206674443) (lf 2214780937) (lf 2214780937)) (node (lf 136902151184567) (lf 1035940071326974004) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728663) (lf 1044931878828441648) (lf 1728663) (lf 1728663)) (node (lf 3383707) (lf 7453340371076686266388) (lf 3383707) (lf 3383707))) (node (node (lf 6509830175) (lf 7822284264148849655836) (lf 6509830175) (lf 6509830175)) (node (lf 1153027620231151800) (lf 9150503897146556252218) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401054597152) (lf 7674539163777948139528) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424565) (lf 747682203089240090) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3539321) (lf 7453232293481722200100) (lf 188423)) (node (lf 11745468587) (lf 954873077803057192) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 9150621000632472748108) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723052202) (lf 6051207673089068548108) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731785) (lf 109955995041803) (lf 8560199074089963962416) (lf 2214731785)) (node (lf 3288670225) (lf 918828888695078956) (lf 3288670225) (lf 3288670225)) (node (lf 114912724066449) (lf 1103509461987557396) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 828747003763834900) (lf 16712130791) (lf 16712130791))) (node (node (lf 102814874558611) (lf 136348770959460) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 126450683117620) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1103512763743715396) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 8191327227616722354196) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 8265096193911231774748) (lf 11208532131) (lf 11208532131)) (node (lf 55530505150531) (lf 1116994970223149114) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 7453223270889304653832) (lf 1859747) (lf 1859747)) (node (lf 3309887) (lf 909828290133966874) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 85765396856843) (lf 972878685588357156) (lf 614411)) (node (lf 11068532859376786292772) (lf 1117009263874179112) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 1117012562409193562) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8781343810401557757964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 864793387331960839) (lf 972891881070067792) (lf 1812127763)) (node (lf 12282388627) (lf 837769590141796404) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 12349038624) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 6125057704176870785044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10477894764999764770828) (lf 1008892084880736284) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 96111964126363120197550110) (lf 8265060179407863906358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765696389844702937114) (lf 828739306377019400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490077) (lf 6493992586751244533782) (lf 3490077) (lf 3490077))) (node (node (lf 55528894308389) (lf 94561490010152) (lf 55528894308389) (lf 55528894308389)) (node (lf 954873085387358340) (lf 954868680830386240) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726957799) (lf 7453277314084833198088) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457357) (lf 972867685371379744) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 118759604551712) (lf 1335435)) (node (lf 100617059360931) (lf 136347495333928) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745161) (lf 112163608428616) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273269289) (lf 7674755336560062316552) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552966797) (lf 119856096297000) (lf 1044936279760633894) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 1008900880973856812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 134702523547656) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 7674638245168773726220) (lf 1007715) (lf 1007715))) (node (node (lf 954848892909928580) (lf 1008916277022687304) (lf 8560226106682844512324) (lf 954848892909928580)) (node (lf 135802102669479) (lf 1035933474257109044) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070629994644) (lf 1103478677137915946) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17248821441) (lf 828759098391920660) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 7527091322972686172188) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 8265006138411358617658) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321375) (lf 6272568599774962565128) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 1044936278686892054) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 999910174259494944) (lf 9463472261)) (node (lf 57727112224777) (lf 1116994970222805032) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 8265096220299510841420) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080093896) (lf 6272559594774731063308) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302667) (lf 981879282806915083) (lf 7453340383171314171946) (lf 1302667)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 81372115107860) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 6051207677487115059220) (lf 1728691) (lf 1728691))) (node (node (lf 5972959253) (lf 1117009263874179083) (lf 5972959253) (lf 5972959253)) (node (lf 16644513974) (lf 1008922871206674484) (lf 16644513974) (lf 16644513974)) (node (lf 1108007568621060246) (lf 114361558278224) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3293449) (lf 7674728321559367811092) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 8486367050803601473564) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 954865382295502906) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 747672307484590088) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359031) (lf 909811792090497050) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 828755800930730020) (lf 4899282953)) (node (lf 11745452195) (lf 13422362664) (lf 11745452195) (lf 11745452195)) (node (lf 120410282221763) (lf 981901273710936148) (lf 120410282221763) (lf 120410282221763)) (node (lf 893029) (lf 828744804203675660) (lf 893029) (lf 893029))) (node (node (lf 5436088337) (lf 123154631229492) (lf 909831590682116158) (lf 5436088337)) (node (lf 864788446912544912) (lf 954857685714108460) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8265082710607389065360) (lf 101165137092630) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 738671705165398036) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073901723) (lf 15436177510) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 16643981364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711950553) (lf 1044949471014486096) (lf 16711950553) (lf 16711950553)) (node (lf 3293463) (lf 828747003898052630) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 8265123215508996046876) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 7822320312737077985344) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 6494001586253917896712) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 7674728324857902694426) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1663115) (lf 864776899690758172) (lf 8560145024297365651492) (lf 1663115)) (node (lf 97318390292645) (lf 1117012562409111592) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 1035951066443448416) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449944145) (lf 101164465258508) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 1071975470918910040) (lf 14161191059)) (node (lf 1387172460461703204) (lf 100062269456436) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569923) (lf 134705744511008) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812360888) (lf 7010501419716539875348) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1279039888305586188) (lf 774704901304713244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405495) (lf 954863183272247350) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 5534689829625983565832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293473) (lf 7969732112650693017622) (lf 3293473) (lf 3293473))) (node (node (lf 88253503491431971867082756) (lf 918828887084204072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646787) (lf 981890278594658368) (lf 1646787) (lf 1646787)) (node (lf 15638257831) (lf 855785093397463048) (lf 15638257831) (lf 15638257831)) (node (lf 3211601) (lf 909818389160312864) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 909820588183601184) (lf 548869)) (node (lf 11074289796) (lf 1035922479140667432) (lf 11074289796) (lf 11074289796)) (node (lf 1892547) (lf 8486511185782886891584) (lf 1892547) (lf 1892547)) (node (lf 16577781927) (lf 999900281473581064) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 954848892238331932) (lf 8560226089090658467876) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 15033172008) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1117019159478976612) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315529777) (lf 972854491231813644) (lf 7315529777) (lf 7315529777))) (node (node (lf 14161240211) (lf 102263910334522) (lf 7969903271426765963326) (lf 14161240211)) (node (lf 34638307581975) (lf 981886979388424244) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623812) (lf 134702523777060) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007725) (lf 8560027921910960783380) (lf 1007725) (lf 1007725))) (node (node (lf 103364630364308) (lf 819740897712701468) (lf 103364630364308) (lf 103364630364308)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 999919527894007962) (lf 6272559592575707807752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 6494019608349008805910) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873787397950750852) (lf 3375461) (lf 936853181466918944) (lf 873787397950750852)) (node (lf 126456052375714) (lf 981884780365135912) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564270277) (lf 8265123239698251857992) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 7969930263337716285448) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7527046286980775231620) (lf 327691) (lf 7969876236634862157862) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 10256632915856606773254) (lf 954875280517398604) (lf 8191327257303536304202) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 981894675969933364) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716441) (lf 134702523875376) (lf 16577716441) (lf 16577716441)) (node (lf 3293443) (lf 8560081965106489327636) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 7379535384781250838556) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 7822320309438543102010) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 7674521149379438624776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7969903249436533407766) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 1071971067906097184) (lf 11074117765)) (node (lf 1400875) (lf 981890277923356712) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1008918473428697164) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906463915) (lf 7453151215494289850380) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695919) (lf 1116987273641295879) (lf 972878686393663536) (lf 1695919)) (node (lf 1450033) (lf 9150449846254446313516) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 882786899080019988) (lf 6510223437) (lf 6510223437)) (node (lf 958517) (lf 7674521155976508391444) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 119856096378970) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 1008926169741606964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426865737) (lf 1103492972131467326) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 8191264177221939052564) (lf 3293453) (lf 3293453))) (node (node (lf 6510092321) (lf 8265042150715703230492) (lf 6510092321) (lf 6510092321)) (node (lf 15235326147) (lf 8486484160886587736122) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 936823494652723208) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13422895236) (lf 3539325) (lf 7674638258362913259556) (lf 13422895236)) (node (lf 26941055131685) (lf 1035940071326973992) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 1035944469373681748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 6125012663782550487052) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 837769595577647158) (lf 909834889216999492) (lf 11879456905)) (node (lf 1466419) (lf 1008900881242652716) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 909811795379175450) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 855765297221861396) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043618171440365453450) (lf 819740897712603164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 102266795671606) (lf 12685107357) (lf 12685107357)) (node (lf 136904298930377) (lf 1103512766159634536) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277083) (lf 882787994900365334) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 9150593952646429409308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304034852) (lf 8560036922513145774088) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227973) (lf 8560226083593100328986) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 972874282441244704) (lf 548899)) (node (lf 56627600613411) (lf 102258474123304) (lf 56627600613411) (lf 56627600613411)) (node (lf 48933703852101) (lf 12885721152) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 7674701293364533772296) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112709673787525) (lf 85771235917852) (lf 7453277330577507614758) (lf 112709673787525)) (node (lf 103915460010125) (lf 1117019159478976552) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 16443179131) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657385143260282928) (lf 7453232280287582666764) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3557007381) (lf 12483387450) (lf 8191291221909447508030) (lf 3557007381)) (node (lf 105015777091763) (lf 12482723892) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311307530389) (lf 1103509463061299236) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105533) (lf 7231871355800711905300) (lf 2105533) (lf 2105533))) (node (node (lf 1302559) (lf 954848888547082268) (lf 1302559) (lf 1302559)) (node (lf 864796144299327646) (lf 12214632502) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12913153249393756454942) (lf 7453151213295266594824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408169) (lf 7674638250666331865110) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483101701) (lf 3506533) (lf 909834881834975264) (lf 2483101701)) (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077641) (lf 9150593976835685220424) (lf 15638077641) (lf 15638077641)) (node (lf 7047028777) (lf 8560262102494514708488) (lf 7047028777) (lf 7047028777))) (node (node (lf 385055) (lf 837764092583575563) (lf 8560262118987189125158) (lf 385055)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 134702523580428) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 7453340366678639755276) (lf 2007251) (lf 2007251))) (node (node (lf 2214780949) (lf 13690830859) (lf 2214780949) (lf 2214780949)) (node (lf 9076626847213796245654) (lf 13422362676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577667223) (lf 1103496269726875696) (lf 16577667223) (lf 16577667223)) (node (lf 3482023) (lf 936849887495585812) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 837755299309240348) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 109963645616186) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457315920) (lf 828747002958528520) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 8560226081394077073430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1071984262045827104) (lf 13221798021)) (node (lf 10994520700901422022666) (lf 1116998268757737512) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 1035940071327170636) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 8559955859918876213260) (lf 15235375275) (lf 15235375275))) (node (node (lf 2214731789) (lf 102263909990452) (lf 7674701315354766327856) (lf 2214731789)) (node (lf 3288703017) (lf 8265042159511796252716) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573325) (lf 936830094608564244) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 123154631262304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399648923) (lf 123152013983796) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 936856482887630916) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 8191291198819703324692) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 918820092602056732) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 8486511182484352008250) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 6272631650169745866760) (lf 15504007363) (lf 15504007363)) (node (lf 3211583) (lf 7674611231267590848538) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 85771235426332) (lf 882806693040783396) (lf 106507)) (node (lf 59926403964941) (lf 1008922871206674472) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710789) (lf 136353669906516) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 1008906381418037302) (lf 1044942878038360132) (lf 1204243)) (node (lf 3959873587) (lf 11543543852) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 96764875374624) (lf 1745107) (lf 1745107)) (node (lf 141303956299961) (lf 972858889278324756) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236557) (lf 918820090991149084) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 6051162634893771505672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391773) (lf 1044917583901622294) (lf 3391773) (lf 3391773))) (node (node (lf 24741763391493) (lf 10469802012) (lf 24741763391493) (lf 24741763391493)) (node (lf 954875284611965122) (lf 112163071557696) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407277777123) (lf 7674611221371986198536) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244363) (lf 101166075904032) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 107764488110112) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 119852807651368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 7822338331533634011208) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274569) (lf 7969876220142187741192) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293049477) (lf 9328558120) (lf 909828290939273254) (lf 95118293049477)) (node (lf 8707655931444491223180) (lf 837764092583641132) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1103472077786349576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 7969759128750899150860) (lf 974947) (lf 974947))) (node (node (lf 117108525670547) (lf 954873077803057163) (lf 8560199085085080240196) (lf 117108525670547)) (node (lf 105015777091735) (lf 981890277923356724) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070630109332) (lf 1103496269055787046) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753864851644) (lf 8560036929110215540756) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 6375612447) (lf 1116978477548339228) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 675614713043927048) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 909828289865531414) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 1044942872669356064) (lf 4630618117)) (node (lf 57727112241161) (lf 954865381221548072) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012041) (lf 9150620998433449492552) (lf 15638012041) (lf 15638012041)) (node (lf 16644907238) (lf 666609712812425228) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302673) (lf 918828891312324652) (lf 909828291207708714) (lf 1302673)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 1827023) (lf 936825696562053132) (lf 1827023) (lf 1827023)) (node (lf 2023603) (lf 8560262104693537964044) (lf 2023603) (lf 2023603))) (node (node (lf 5972959255) (lf 1008922874092453972) (lf 5972959255) (lf 5972959255)) (node (lf 12886417590) (lf 1117004865827602484) (lf 12886417590) (lf 12886417590)) (node (lf 1826967) (lf 1103512762401538096) (lf 1826967) (lf 1826967)) (node (lf 3178761) (lf 7969849205141493235732) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 8043645193033766928412) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620231151792) (lf 112162668904506) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025179345) (lf 7969687068957837836296) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473717) (lf 765696601867157530) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3187075) (lf 7674593222366639472676) (lf 319495)) (node (lf 102815948431523) (lf 109957874253864) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500754599946) (lf 126457528238156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 6124994649384040972300) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473609) (lf 116553870114827) (lf 7969930285327948841008) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 8486421102795223040044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085556881) (lf 1044916485665652756) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 7010456383720266088468) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 819211) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 136347495727156) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 1103509465611436106) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 8560262109091584475156) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 954848889621086236) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 12483067962) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930430972003) (lf 7674584199774221926408) (lf 59930430972003) (lf 59930430972003)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 85771235524636) (lf 999900283352629284) (lf 1155211)) (node (lf 11068532859376786292748) (lf 14227767336) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162573) (lf 14630551642) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 738667307118886924) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 864793387331960843) (lf 999913478834339920) (lf 10134659219)) (node (lf 12550824099) (lf 900819985864507444) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 111058526748704) (lf 1794259) (lf 1794259)) (node (lf 141303956054201) (lf 6272631656766815633428) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1279039888305635348) (lf 85768618180636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732417495893935505438) (lf 918834386253217846) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12765696388194831515674) (lf 7453115184498247565320) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522845) (lf 828752501456273430) (lf 3522845) (lf 3522845))) (node (node (lf 55528088969221) (lf 819749693805658152) (lf 55528088969221) (lf 55528088969221)) (node (lf 954875284410613892) (lf 9150539929242110165056) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040927463) (lf 7674638242969750470664) (lf 16040927463) (lf 16040927463)) (node (lf 3490125) (lf 1044925280483049504) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 122058139484192) (lf 1597579)) (node (lf 127005875298467) (lf 426024) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532535098593321028) (lf 8043735289215570313288) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8121032805) (lf 7969903241739952013320) (lf 8121032805) (lf 8121032805))) (node (node (lf 6346382602072256233604) (lf 123151745089547) (lf 1071957877524906022) (lf 6346382602072256233604)) (node (lf 1433647) (lf 94564711301164) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1103489669972656136) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 7969786150348663422988) (lf 1007699) (lf 1007699))) (node (node (lf 116558702747794) (lf 109957874253835) (lf 8191327254005001420868) (lf 116558702747794)) (node (lf 135802102669463) (lf 1116998268757737524) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054547) (lf 101166479269930) (lf 14967054547) (lf 14967054547)) (node (lf 141303889002688) (lf 7231916391796985692180) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 4228112407) (lf 819740900799725596) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 864793389747929146) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 6493929528659879837704) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 1071957876451164182) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1044946171204288544) (lf 10000343173)) (node (lf 57727649128457) (lf 12482723880) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 954875277900152908) (lf 128107668906181) (lf 128107668906181)) (node (lf 16644907208) (lf 6493920523659648335884) (lf 16644907208) (lf 16644907208))) (node (node (lf 1433739) (lf 981879286095626284) (lf 7969903260431649685546) (lf 1433739)) (node (lf 16040452267) (lf 8043645201829859950636) (lf 16040452267) (lf 16040452267)) (node (lf 44535523156041) (lf 1103472078591655956) (lf 44535523156041) (lf 44535523156041)) (node (lf 1108019663920054450) (lf 6272568606372032331796) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972860937) (lf 14227767307) (lf 5972860937) (lf 5972860937)) (node (lf 136352328261814) (lf 116554944118836) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 118759604838488) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 7969876226739257507860) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777233) (lf 9150449837458353291292) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033730115) (lf 9150539925943575281722) (lf 5033730115) (lf 5033730115)) (node (lf 123709958062288) (lf 792708304429383688) (lf 123709958062288) (lf 123709958062288)) (node (lf 3408183) (lf 936833390257373210) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 7453250307880231714852) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 954875276826345512) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 119860995244116) (lf 13758980291) (lf 13758980291)) (node (lf 893005) (lf 7453160222693544607756) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 136348770959412) (lf 936853188446388286) (lf 5436219409)) (node (lf 105564995961004) (lf 9150539918246993887276) (lf 105564995961004) (lf 105564995961004)) (node (lf 941365585509941392) (lf 1103492969447112726) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023607) (lf 747678904554356756) (lf 2023607) (lf 2023607))) (node (node (lf 120409073868947) (lf 16643981323) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 7084387493895012302902) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16711885001) (lf 1103512764549021776) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 7453178242589612261398) (lf 3408153) (lf 3408153))) (node (node (lf 12013854883) (lf 8486484144393913319452) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8043681241621995257920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 828753600028393480) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 8560172040397571784730) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1155085) (lf 900805696709787676) (lf 7674728330355460833316) (lf 1155085)) (node (lf 103915728511147) (lf 14630469672) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531337228) (lf 1117015860944076896) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449944113) (lf 855760899175350284) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 1044957171689521246) (lf 10403111059)) (node (lf 1387172460461703188) (lf 12214255668) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698569875) (lf 127551604064288) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 7231862348601457147924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405487) (lf 8486457137089800208438) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060489244874) (lf 5682263782215928414216) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195173) (lf 8560027923010472411158) (lf 3195173) (lf 3195173))) (node (node (lf 88255274378863047984037892) (lf 954857684640038952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794371) (lf 8486484164185122619456) (lf 15503794371) (lf 15503794371)) (node (lf 16040911075) (lf 882806691161735176) (lf 16040911075) (lf 16040911075)) (node (lf 3375445) (lf 936839987327189024) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p34307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20643ea529b855a066c1a291cd06f61e2442387d08773430c1198e0087630ee438783b08fe31f5c3f8478d80de0344138803501051e0642387810f1207fc30682148e4f0044393878ca5330a6c94bc0e305c54a5603c81a92515474e07391d2a423484412851938082464a914c04100c9163e2c780b32452205a949c0df093e02ca3a7c74f01654a460738017251f10dc032528d81d612ac064528b81d649f2944c01700c147de8fb808680d7010c03551dd807a4772943c2b905c5210e42187e50fc60e82942c26505ad1d563aa80b2a5070aa48e6528181d649fa3f6c8590fd949fe03d82b301911d2602980b30e92215c39b805f000a082a93ec4ad019149ee29b832ea4f3038c93bc2b5019149d620984caa4e3066c0389270a4e702ec06382e0a4e303d41838728a4df0c141bd5257a4ae0dda936c02b010d16462d28590a4d702ec1715269a4121e623a6c0b30e9a482402f47538ea602ca933c26505c1499605b80c305c1498e16782d114a149863a480b2a4bf10cc29e420b8416085292ec6f90675496e109878d10321d740935259868a0dd292bc39705c51d563aa82188fa720dc3e95255906e1f4c1bc5253816e030c17151df802202cc8ef8720a4a320643ce524f818e138a3f3c8470fcd49360eb8298a49703dc8e85249876e0d028fbd1f701650a0e023828303ae0802923c74b0165491691a83a0a48748243a15241856e0e42124c073049148fe16683a08f8b217c3e2523d906e1e6a91dc04b040d478e02591e2a473020c91bc79d10321d1a900c07701c60a249005235909a1f72919c04300cd1c9e40c8726a4630ad4111522f8dca48b6384884b10be2172915c7b70f2321043c85229906e1d3a913c6f90679489605b91ea8dcf1b04274854b0dcd1cc63988806a447008400a8206901b217c40652218da21b941848235073546be169839a8f8746bc3e1484d909e21323a8c7510165200642f8800a43f1b1c17582fea317039c8f547958f2a462c16b473587361cd43e1521d85d60bf290dc1a7072948663079142a42f12bc06452158976168a909c317072947d607091f4a3a306ac8e852118166477c3cb520f90ae1e528c8c041232148362188068a38f00f48e3520b908e1e22904c8470e75481e01f9205886a019a394c0550e51480e43487c28e8321643a051478d521c248a38844a403011c04f51ff80e6015c0e991f1049647f63c391fb90b21e5a3aac7550f1147e602b91f0a3ef1d2442b873ea3eb01dc01e809ea3e71d3405951f183a608528b3c04122cd47be04182d70e8247b642c87aaa3d700fc03047af80fa12a40644759908e1d623aac8470e991ca6059874d0e4b1c943ac812683ef1ca43d741f390ae1d520f7c1ef03ee07cc54f51e9808a01828f3c8370ecd476621283f28f0b47643c251e585820cba8f1c1d5040d478642b87848ecb02cc3b291df90b21d2a0b2c07902c947760708060a3b703dc09651d990ae1cda8ebc16f10e54756394878ca3a700f403051d1862e04b2105c78d01661ca43a842038406005c10551cf8882019a0b4c07902d147360e9821282d303fc0b447a985ae02cc3d488570e91472e05b80b9072920fe0ea82248e5f1cbc41f51c98032009410040638086018a8e3c0e100c9216e42d8708a38b039c17051c380f205a21c7c40b096e14f21c6c38f01860e328e0c0c507211f0636583e70a291cce39987c0a35b46b43e151bf8d96156437f41e183be078435f519d86d64672373c509100e1b9c398c73110a546f60de85b0a377024c24c51b9829205da8dbc84b0f67217c3d951b5858e0e6a8d9c6d90d921c6c19a86fe8fb345d401347358e6a1f628d8c1c7073946be39a87d907391ef61ce830b0fb21ed643487bc8e5b1ed41ce872d0fb946b643487b0a32b0bfc8bbc70922ee1ed2395c39d0fb61cac42e9194a3571b0437351a98ee2200e42788029017202c434876c8ec31cc43b051a780960812409c81310461f2a8d2c7ff234721a440551a18ee2467e42787b4a33b024c0c4519b8d5a452a8ccc2bd04c5465e334846109211396426884f103d136e26d80bb09c9465632f87088a6314dc2988108a327039c03051918896019a8c7c0fb023545861e4916098ab03dc08d4c4f989e183430f8c54989f314430a8c4ea31b046c0108206a317215c3d4518986ca0d7a8c3c6d70e0146161b48716a3071b6c205475b906e1d6a8c0c40b0bf717c42fd86bea2ff0304013517d8cba45ee36185e722f31c244159177909e21828bac1d903b61afa8b9c6db0962102a8b8c6d70df545be25d80c8a2db1acc35c853ca2d71b543805169958e0d945d15167889201928b2c4ad09c5458e15c8678a2c301f425884668b7316e438b515f8a7a1b6c8ae515780fa0f0c8ab515d895610948adc3c10815456625584310815018e074843d00c5455e24084a908cd4556384839b10ba217c3ed51538da2154437351518cda1abc8a7c36d0e2d4536357914b86d61c5a8a4c5710e12202c8a3c86910b545160ee8262a2871b0437285e12283212c414c85f105144fe13a913d8e121e8c4208862a27703f4083818689a3134426c80c8a273041c0b151378d821b44373513589e613d401351338cc20b4434943478e0a0bbc1b88346a263077415d822a88f3197c23c512f84220902371c6c10dc5312e26284c91895) (ReplayFast.packedGroup 6 0x1e9a3c9c7e50f251dde3f287768ec71f943b1482190462082403c823100d1fde41187f68eeb208c3ba482d908220ca3fac8410fe91fae42087ea9037210441646a990d21aa23ebc7d71035206640c88388f0720643c14817906e205a3bdc8370ef5004642c80108eff21643bf470990ce1c22430c8650e11217642e8708908b218c384472190c21c22354c8450d5100463908010a28b0d140cd82ab06e944e602b92828f4706443d148478d8e48723cec6d7237d1e5e03d91988f2b1b248b547698096463a233c07d08cd029e03b80a6814701dc051426380f6098a3a5c07b22891bee36486fa8a2f1b2c28b40a180ee028204fc077013d029603b80a48a3b1b2c28e45198d96146228ac6cb0a29146e365851a8dfb1b2437e47018d921c0237fc6c90dfd1cee03c913882c701e40b1416180f205820b3c07902cd1c8e07491668773123438b40b3877202cc85090cd1fb642f4151807103a6409406d87231d5e09a40b7824b0f3a20643a38083005200ac01b925b1c191c8e86690251fb6064485e807123ba383409d87231e691c963ca824a8e4703dc06d8d47025a06b4884872304ca099c83d8141250a441a391c23303a60a8c02b824b23fe1e643cb85e9108e216439d874b252644148ae852d22064afc88340b38772489439180b31fa237d4696908f21663a6c038819b055a0d140e980cd04a21e7440c8769201605bc3d180031e4209941359065250a48e2059c2a501663f246d98e6f1f9a3ef4119806f04d2074c12591ed254d02ce15280710e4a02cc6f68d211d2a401c06b823300560e640b7813b23de3c64132827120be050485f92858096148c29784bfa2ea0822059c057033601c4152834503a64ad4128812d0f321e5c3ce80b7018a211c42c88190e761d2c3a392a901ae02cc25f9285256d12fe11980d700ae01c495b802b04d205bc02f926d081a11a425f84df20714ade7418141255f14b475a52a9854a371495b8d76a50b09a4001472580e20a948458de11ffa3a3c1a280d702de00ac13487248e4748941dc87231bea402c29692398282434a3d1c07101e605b40a54723a44a0ee43918ded0f46401a8f8c5d3004d1e8e0a0852d217d1e2642087a28e4748941dc92850e4636cc7de81410a5a3f8a391c1d300ae01cc152819b068a09443cc8797108e216439d87890e961f3c391923901ee04b40d692a901ae08cc8f885e9255e0e6481e9293207214b48ae903b205e4afe018841500bd4abe0cd82a506ed4aa60cd82a525523712391c2a500e6074c1a282510f2e21643a58799108e1e2439d87230336015c07992a102da371406b8233005a02cc8f8801100be126c2f483bd081a102a91cc2a500e6074c1a282510f2e21643a58799108e1e240cd80571b1e3bac06b8233073202cc8f8849b0bd219c47a586790172030c91c812ca50b37847fe852d028242a291cc0ef002a0d1403982a500ee0944950879702d6216404f87ab250948961dc92391fa2423c859807103360d1415681d304a21e7440c876923ba3a6c957900b02de4a8407992251e414abe03880ef01ee052c0b88f20a4730ee41529239255e3f34038900701b60e648ee8e9502de4afc960c0290082417c116827123dd4afe95e80f7244b489409652bd9e32401c95dd205027a42fa95cc55f22e11e0602b87810f314abe152807303a647749578e6f1f7a09a4125879710b21eac953822d046a3f147f28041086e019a95bc0d104d205bc00152af854a074c95a92af045a04b405b922500c24acc02092a101e63c0295ac0ef01ee4a84959d2b302de05b472352b39d0605c477552af854a01cc0e9834504a21e5c42c87cf03364abc13492a91d054abe1528073068a09443cb88590f564a9c74180d1000605c4957803f1dd5000e039834504a21e7440c87472542000c04152a7854a4a9a957c16b1d0605c462a8eeaa54f036c1cc82d6a54301cc0cd83452542052a91cc2a521163f24039819b068a3ff406d91dd1d1e09a40b7824d0f3a20643a38769255d47b68f687968e4b48e412643b987721c9485090cd1fb642f4151807103a6409406d91dd1d5e09a40b7824b0f3a20643a38083005200dc92dd10324b310ac0334725a4b23f4484790b31f1a01c40cd834501ea015c15681d3060e1c9292cc2a523ba4a9c92c8fcd1f12066c07a830724b6417c0209007256304dc90290bea4b7015c0e7822d24b54966152807303a649647af8e5f03360d14068826904a21e7440c87470ed23da40b792af8106000c0a5525983a601cc152819f060e49647378fbd04d20e64125879710b21f3c1bc5259860e067c0e98073054a0d14128879710b21f3c92c839707324ab619b9018a54f0a948458fc91f0a3a3c039819b068a03d4134824d0f3a20643b492a702950ee61dc8e0d25573e8409a9024a54701c495143b9877237849528f848ebb049c3ae87d506f54a9609a8ffc87730ab41dc83071ebe3e347c4807103360d140e982510f2e21643e792a4a5530e641bb52a586ee0e647b451cd808a046a1dcc3b91b663d7c09a8fbc87730ab402b807103364a941a281d304a21e643cb884710b21e243e791cd24b20ee41cb8336a54f05bc7fe472584a21c943cc52a59f124a7c6f652a3829e4a863b38250a4e30ab42d1849b24e14a7e09a9006a53b168c91ec4f70b091d9e91e87668fab)) (q (ReplayFast.packedGroup 6 0x129c7124cf79d1e074c150848f045a08cc11a8cf71d0637147f8903f04d20344020824b24a21d1c14b884100ce05ac2218083006e40ba67bc23323dd1cae3a89251059e092a247ce8f03a60a8403980b306de47fc06b848f19ee33ec741826904961c9492887470e5620e23c0c3430721123e8ff8e8f01664a1477590192496123c7b480e5033203d409c903920764a4c3449227207d123e0598e8f23fe4a14775924b1ed2066407a8139207646fc06281af207a4a4c0228cf901ae02cc3c081832536028c2479039091a497438b448f99f2035c0e98057054201cc24f875123e64944904824b04ce3fc492e8717091e40bc018841300bd4a6e0e98057054201cc132809d049647ec923849f207210b426f5293860a1d6c89c51bfa4963da403b80d7237e099413382031fe149761d486f7067546fe0cc81d300ae0a840398837049647ec8df92468f03011467c80d703a60a84039809f22d609947f8824b0e4a00bc3c0839724ba40fa942c131027e3da4941c52d20751d9e28983f88297052c3b38250a2d745ac3b48291051e0d7c433c8670e2d49d6182926d80be1e1489c52698972456a8ffce8f03a60a8403991ef1d0609a406891fea4c301040304d2d9a5a1e6291cd2390e2d496e16280c9093612ec3a8819d1c4149561828336a4730a44912c48d014548763358294a3ff092c3928799072e482c1098305255947de0d591da852f3a0c9598eeb0066020a149c2970e2a0a4a8f7d1dd1b89472610081db0cad46fe24d867101920b1482051a78cba20ca8ccc2c5072146361e0842907e9461e334871699bf45e42f243b999be0ee47d25173858a0322747c0b31ffa45cc84b80db05424774747826902de435482a804100ce4634788924b1f0a04dc8c3518d827a461e21a90a8a2e7378484b813b1e22492c09a8f84a2e30f041fa516b808a442e08d80210411219e1d4838c800b09a4150807310ce001439251038cd60a6286ac03503a243360419237049542f618b83368983130402f505fa4d2017a7edc7090fc60e721e3c3c7078a1afa247c0470522123c051431f858a0e4a126c7b50f6102ce0598305049a0c7c8668fd12166348615583450336074c128879b0fa60dea3d1c26504050de60b88330863f1e8c12680b306f242f418f90b690d3218441085ae863f3a5480383991f9a05bc7ed905f01a2348415188691bda08cc01581350276219c7c48f190282099418f80f7009642fc090850f097d21a674a900707323f340b78fdb20be03440388d2105464b044348f89063e435495e4fdb854608b47ed50d581ee046c09084ef031245d41b691a69fb7034401a827110cd21a60b782a300e203441cc92c125610de612682a30f4602cc18281d310d21e6c3e990d506f23f6a86ac24d01660c140e982a30f4621a43cc920b042608d4119822d24a21d1c3cd87d321aa4aa470650d5a1aa0344134916b204a41ec885816f0082020c03380370886440a8b5c0d104d24514001839902d64acc4208ff0a1ab3a0c7578399228921a6125886904d239ba7d0c7f710c11d6e3c5875b024d34b6905913890d30944125834504d23aba3d1c24d01660c148ee8869219a3f448598d2d1bea0aac1a281d304a21e643cd920b23ce1f4c1099145045e08dc861839720ca4354023900b0f463c8409a8f8d01ee046c1a081830dea1c5c148820290d3477412680b310d23f3485e8ded0336401c09d8f19060a04d47c48045217a08cc69082a300ee050485f90b71f42084c0e7916b20bd437613291a69f430e6492a878a9a8f1b7c1994869849a0a8c8ee80b3060a074c4348e0d204a08cc09a813b22723e8479a878723f6092c133907b008a351c03b8141220e43748b5c0f7063e0c4c090850f0d7e45d48f8486983a60a8c1828869046637146d98399068a451412891fb0f9d21a60e982a3060a44e43c3878b23f61f4c128834506f33ef41cc819506f10cc6079885e86530ca435b8330849b02cc1828fc92142422c8478345055621a47478269049a1e6c3e9914507323ff28b3c0f5024d21a67e490a10336422c1558345211e02cc182807723ba37849528f851ffa0e641ba813b0f9e3c448fd804501ee094412681cd03a2099401391c920a91d760d1875c8e4b0a8439240038556000a433c06f23dd219603791f68417015c105475580ae1d52431d1730a79217e15592a090bb015c94d485981b249d22c9c4a70b25215e3649170909f1b248c348418096463241cc06f24d920de15491fe80bf014c02f45758e0615d22b8c7030ae1178e36185e28bcb1b0c2f2414b80e2052a109c0570425021e0378086849f01cc127424b80e6092a0a6c0710299053e038814e810701bc041445380ea114a10bc057042d086e02b821a842b015c10a421980ae0862093c055024d114603a845088ab01d422a408580de0212044c06f011111e6263847886031b1c18042ff8d8e0bfa181c6c706051436362850c8a171b1428545098d8a142217ec6c705f90946039825088af01d422b46e58d821b922bbc7030aed15ce381857286971c141a543498e0a0d22374c6c10dd1141e3628506849b01cc12645e78d86179a2efc6c30bbd178636185e0906b1b2495c482b909e20aa419c85f10b91dbe42f876e9047215c93047e590ae20d23f1c7e50fc51f363f287cc8f771f943dd47a78fca) (ReplayFast.packedGroup 6 0x3cc3d18e469bc33c446f08ffd028204d4854852d1f09425e1e6905587961afa788c00523163c427e4c07305560d149084f11800a464c82a81d101ce3f2478880f31ffa04bc0b690971f0a217c7d590a0a2df1e1410a516ba03244a615b9115874e4202873c4ab081543566d991d31cde033c7de50d389de1452861c28d24493ace86180cf01ba3aca861ce8301a640e285bcea5019e4062859d0b301e6217c75780cf204942ce77580cf1c8d0cc670683311b1d34b66968250a11f363c0b68dc4a1170adc0d583170725420e3c28212a10303ac17150658852102a817d2510496099416f500b893e208a7f2c1ab01913c06010811a875b0eb438b4e8b9d160de47804fd1835a04b27e6c6690cad3e8e6d28e0124963e8c6c7834301e6052a7d5d1d1002a01827d1c1ab056e0e9c18b838a9f1b499c1254f79832206647b44f4987220e4c1b38f489c4b03240d68e21094e33ec712419b833606448124f4985e20d7a79dc3a71e430adc1714e8f8702032270fc1db040d37d615b81af25150ee60d783b899f719e467bc5cd0cad02ce2ab84ef0f81001600290c3000a02cc85b4ca1878e0fd2395c4bb237d1c9619383230d7d0ee6162916e816700147ea872b03a60a8c0598269000a33dc0b78e8f087200a401b8e0124b2439a059c0051faa00147528cf7000a47747008141026a43cc2968f96800b02cc1dc8005211e3f448598e9b0552074c805816f019e1e8c8328ca10e4a37d2650ce9b211e0aa47e8900b02de033c3d19065008233ec9258f8d00ce04dc6504cfb9d36423c1548fd1201605bc06787a320ca0104790813d00ce328621a90d28f4709ac86a47258f4610e601580cd219900161dc80b30e560a8c65080051f9a39bc0e984391db2492c7af8725026a36ca392c2a31f9a39bc0e984391db209a41258799241601cc06d803f19f647fc3924cfb846a019c21b8fe48873036c0b9803319f500160028439027604d478c924b1f1110e615181d3087200ac74744398276391c92581351cbd00160028ded08723e2492591d11e32005495d4439825e04dc78c9207217d00168b5802908723de470f816f006600dc002823500ce3cec9258fab08863e8a79dcf4908863cea70fd08b1cbe04f49258e46887345ac01481d3032201c406d82a300ae04bc09b90811aee363c70f826902de00dc1258e1323f6494428992470e8e0484044801b004611a41f8843901da40bc70e5081826e00a406d82a3211609a40b790d5006e001411a80672102420c8c884432229420e8948441222d4206841844b2101001606d826903a60a8c1258799241600148ffd13923d30e5c92a516b83a60a8c7478d7722d6397c9258e47027a4aba8b5c2a303a63a3c0978e47007e04dc845d2051d693fc622180669ef335dc6d280332496363a747c0db02de33ee13490cc99433ef467b900690cf144c1fa472b9f923a3c84543b9816647741dc8df5201604ec09a8f2124963e32260c4ab09b9123e37c863e8773477405983b91bda123c78c924b253e3e22247c13b200d0ee68ee80b319f6130407283b9045a08cc11a8dd5194236cc711804719ee3fc49258da5026e210470f81830df20d041d4923885230a44147871687734774059848f1ef21304072848f01b612f467d80b310ce45ac022924b028204d47d391e91f56111437c872b04ca027c051818307720ea41a0472b8e5620da8f4d24b008a039425e91e904ca027c051818309160ee47d1925d0062105c93a51e983a60a8412588370f3217a430b920900be45740188fa28e5717a431e44c199f6074c8ee80b30e5602e405b84c1045a08cc6ea8db31b8a47a46c788410122080a8f7c3a90e2d47a60c882a102da03cc0a58343025e484c6d251d5841245ce01283f28e5733ec0e98057054201cc8ee8077016613041198db31c3a33dc0c880df205e1caa260d1dd0166123c2608f799b6604ec76c924b026a3d7a260c48f19f602cc433819101b6074c02b807322e645ac9258141026a3e9c7d286f909823de41a083970f461c92260c2a100e6099c017824b0f3247ec90484c1248d472633491c8a2e745ac9259173026a3eaa8b9d24b026a1a247d2516b8276050409a8f450a5a3b12247c48f1f7933ee7478fc890cf33dc74780b319f6219c05c80b701c2039470e924b1b4a03d402280db0322074c02b82a100e645cc3a891d504260c148b55173a496369424f8e21026e149470f516b872a0e4c1a1836306be052c17c816b0235219e0598e8f19ee33ec92591e91b4a328402280db0322074c02b82a100e604dc70f91731c3a45ac3a891d524a2084c1258251060a09941a1809f0146060c433516ba2e638749258da501ea328402282a123fe37548b5818323de0994051848d0e2e4a4c92e51ef893647ba8b5c04503a6027c8b58265060a34b412551ff8936099c8f7c8370bd219c471291bf858a19e28b9c07703a6015c1508073205e1d44928824b04ca099c1018dd490cf1234433502f8936127c2508e21205e389281fc5371b493d2e24d8f43093e12847a38f4b205f06bc8b94cfb99f603847f8cd8f025e04f46d2852d1c3d33ee0e982a119f6092c128826504ce0d0c8ee8d8f1baa04bc0238da5013e0c5c0c3836b071933ee03b80db0322015c150807323f6494492391dd1b1e04bc09e8da51c3e06ac294925b1c42))) (q (q (ReplayFast.packedGroup 6 0x1bea1f7c3ef00320fe2838c8450e5e1a4a820c0e5014540fe4038860a07b1c64817c5950b8140962788516a00f1a942ef4ffd900220a42ef86a30a0d3f2627785550a2d3f16278851a9f5b01bc03982769f57197c6f64fa98dbe0cb27d3c4ef0a2d3e96230814a8f8f1f1c8cf921e9f47096c8c44f978b1216027c6c4610afd3e263ba88609f0b01c403a8dd509d2203c7bcc8030a113da615e83909ebf2134284869923553d2e0e385b49e8f131c32f847a9e77046428d4f3589e215fa796c4f70b013c661b287169e2348d41ce427785a209da775c11502f53b663fc87a704f13b1612d86529d671c2434a91aa9d4b216c175920306953a2e91686e29c4b096c1ac48118fea2042710c2eb069537b603a806f1bd9383691691aa9bdb131c23d4de180e201bc0e081789bab13a42bb4dc5857a0d5490d47738fea1dca6d2d19d06d6032403b81889b1f01240504d2d81b2033406b8e9c83e707cc39f4d2182e6020a67cc2a507320dd23d1c03101ae08fc20b805e8f3717343284799807a02823c0c59f0af313dc2bf4379834a03fc0b043778cda125a198c5790e750b7605d85cd237d0a5e15b82e083870694096414b89ee16542bf40d58552074c866405b81a600dc23a8086800b05840b281070afd000e002800300b637b48038141026a42fc2968f8881570b8406384de80b7401c073918b1e3201a409e8435217d000e0028de10006032c055805b01aa036406690391d06406467c8fbd0552074c0a580452186070c7b4924b01ee40941a282510f32482c8e6913903060c1438b812d075e37520e1c1c3225240920e1c2a903a60d141838d2c82971e04775813f250502ae001800521aa000c6f0800502960a5c0558e010006032c8f540ab81560aa40e9918b1b8a070c16e8da524960ddc70642dda3161e8c8948e0c852f0aa40e98331052e0b742238e8a85bb032c032803d216d0a5e06591d325663cec859414b80060014759814b23a6037470e41b1888e01a20a5cdc523a63aca001c00302963ef40a081351fc614b47af419b816e0b820a5c0031bc2001414b814b0336388415b916b026a44547cb419b800a3784001814b052e0b741bc80c3036234840a0819b1c491d1e07582e08337052c14b83790186066c1a281d3055209443cd87d30e8d34860cd82a903a640941a282510f361f4c812874781d6495a2dbc02f00bd0de61bc80f7025a0c142db81411a4238922dbc19b01d60aa40e98057204a40f47e48d8f094e16da1bcc19b01d60aa40e9805725560d147e48251093649443a38379028204d47d38fa9094e3eb415c928d085a01dc26f8e5f08d200ac0b7808486f30d1415480571ed23e1481e42dd833600146f0800302960de40d682dd25551d762ea91f086f314dc1bc45b7a50e41021bcc19b25560de40a081351f4e16dc256929c86f3074c15483451ed203d409c92a3207615ac2db927082971d7414b837902963886925852d1c41052e15b82a903a6015c0398f791d8a04d47cb814b1d493b1615b82a903a6015c0398ec520323a963a883a7205d0de63ae829706f2492c2948e21a0320504879475d852e0aa40e9805700e6066c3ae80c3016e38840d68ea5220a442424f875124a23e32752c1d300ae3f2476281410a5a448c24f91269c430a5c3ae819b255606c416ece2105b9180e2ff86030d7d0b760e982a9068a09443cc875905ba3da23aec75d01ee04b41828d21204a0504712c52d220d1d760cd82a903a6015c95583451f920de40a580f5026a0c1c3ae903c86f30de4710c141026a14947d343799ed204e4292903a852f0aa40e987811c4a388414b908b03a6015c1bc8dd5818642021bcc19b1baa3f2424d80eb0f023a9409d813f06f240ec741852900ee40f406484a705724102752c7811dd605042968f44852f015c0e982a91c4238943c090bd0f02066c6ea8fc91d4a06b414b813b1d8b40e424f903c9d4b126c752813b06f240e474184a100ee038c82082b901913a963c08eeb052e05042948f449c4338941d38e209c4b3cb409d90189c430e5c0cd8dd506ef0d14128879b0fa60dda14bc2971e85375679a813b2049363e1cb83451f92094424d879b0fa64514182812d0036005407792b510be038c0b580c905b2027a3c0c7811ed204ec7624781826204d477542dd81ea0c1c0934297893e3d1a0a5cfa5093e3ea2001cde10552074c00282971b6637141988e011b66052c07580031e763832001c14b01d60aa416e819103a6015c1a28fc90f4609446d2879b01ee1f4c3c08d8f1aee05bc93380029b1f0aa407b8781093603ac03b90c31c491e06061926f0259052e7008e1d1b1e383415b82a90322074c1d3924b1b4a03d479d80b701c635dc0b7878102950b76022804b1aee0b746ea4d8f8322074c02b8fc9093e388481f87a383a60aa41a282510f361f4c07a830710be06ec8a243319b8a06446c7908f025e3e8c1984297800a1e8c14b4e8b9e5a406409e90f28f47039c9064297800a37848c5829685bb05bc3d1429785520a5c8c98fbd1db23f148e98e6f02e61e8a14bd1930552074c02b829723ba4acc7524297a326039c03991d300c24acc00980291d163c4415b83a71f560b747bc8265049647ec92892470e8e3d2c14b8083025e397a7c2c0f5060e1d72752cea50f4641c2788ceaf0f4641ea745c85f1d16) (ReplayFast.packedGroup 6 0x15be21e826d0d821c142b7894f0cca1c243dd88eb11b921be26985c48adf10f41858ee710de22ac2b787150e3a0c2c05f80bd072a0ed22b7c07d00f601e432b86b90b0a15ba455c07d00ee007c009866925c115be17787050da21b0405f807d00ee01ec00e80790cae171c2e6822b000622ac33380810e42451c735882b0ade24cc4a3861f07ba177a455d2a1124e451c27489288f83201c283426d887a1f0445588c304d923ae0fc8846919b199444748c38b4a1b0438288c3018202d403e80770cb6199c950849725be1252136cee7061622ac36886c10e0a01dc03d88870a8621dc8d5884b0f6620cc423827304da3a4a455c87906d623323e0c30b11561f0447588cf11da052403c8e7e8f830c2c21e88ab0d821c143e08665118720cc4259152915b19e432c47c18da21b04382807700f21984419884b235614fc2a6893b1242233c27789470f82052449680811cd522ae21e86c10e0a150c45586d12356212c3308832915723c408892bc887b22b421e88aa917f3b9476a816f1c8110f61859285119e22fc03e807700f23b9c43981491cd63f547ae84ef1186155428a8fd90aa604e44598daf0f8210f445b846d1fad230e4398079118639fe0de8fb89177212c3d9921e915722ac17786c11176152c08982ff0f721eec40388550a12454c2748e7ea5c3125c24a84d307e94b7e1f384e2a5bb0bfc96dc7bb10aa46aa96cc07700f6497414952d78ac2145296ac5e125a7206c3db49538c3e1854315895308062482968d2bf11314b3e174810f05fd4b3617482fe9203199448348cd8e0a1b0447888cd12024a6a965c87b119e043c46d4f5b90ee0994009801d00f2082444781f91d9e3ecc0978f5aa5933b740b78e38a58f45dc42352c599f61952437c86f10ee1b440f688470f76215495f430b86160cf2961c6c125853b4e03d8ed3258a05bc0b88ee0a58b3b4c03b807b1c7a05b473d52c3a45a4afa960c5550b894afe31686e4a57b1b042a18f5f90c21c844038f5ea5431994496430b86163b9e1b592b49d87188c2f04ebf82260bfc95b8eb98a8a252e2748508920301dc03c810b03150c2e185801b0026046c46cc5591f4d233e03e807925650c2e00d8013023602d4030928500ee01e443d830b11ce21e446688eb05d60bfc3dc88071d724a8403e807909ce13a42c288ec8297052c476487b90f6044408788d890f721dc089888686170c2c00d8013023602fc00e8223250a221c44d80b50026018403b80791d72240409b8135037a364c2ae89368617006c009811b017e007411180b500c24a1405e807b00f2233c43d887710de0bbc17f87b10f721ed44038901061636146be8307072a3632185c2ef026a050475f830b0d321422480cedf1b023aec18382331dce0e9c77148cf8036004c08d80b500c24a144a588cf11320ba417f87b90ec2201c761807d00ee01e475c814b120213a4950c509026e04e46c04ec3920615140de81451dde01742af88fa9297006c009811b016a0184942807700f24a4c4a58eb91d86157c95081491afe04d476652a1913a250c48d81bd00ba3602761cec30292250c2a281bd1ddd3b0e03c8d7f02724a8275cceb91c6605bc75d494b817e007411180b5002601842ae9285017e02f403d8079072a252c75f8ec2929701e495f8307257a252a95fcd8d02723cda95ec1491da13afe75f83451d714aee28492b985fe4ade3dd8808a56b01dc03c8188a56713c42c252b185c60a4a2f7c5ef0d7d4abe422872f0d154ab64228fb79036177a769c07700f601e47348fb702e63b4a955c0bf016a0b8a92ec013003a081a347c8450e5e1a3a7ddc705106539fe03e88bf0296230a736ce7f1cd91cce36887329cff497477381711cfd39b67368fbaa553197c4304ed78f763b5a950c07700f24a8476d52a580ee01e47dc8e6b02e63b52399c30b23561ccc42a52a19f8205cc73848f18cca23c294fc4e309294a6e1759194a52701f403c923c849b1b4417782ff049a0c2a943c71503111ef636882ef06e21ef2942c01b017a04b2398c7310a114a0e36b86fe9ef33de43905275a07e141a938c703106549be36086e31096499e41488330d3a178276bc8550dc939b676b81731cd949760b6816f1c85496e0b88e86a4b30aec0ee8224907f0ad441f52578092028a52aca7114be0f6452a511f83c6079435f44e181d61382832c3c120c940d688f85a70b5a40d288fd11f0b5640ca92ac2b305c1494632e90cca49713a42b95141a2821b9291cc3fd004d489e3978850a44b19643348466a4371c6436b855d066e1bfa7b8c1d11ee109261348248a427012c0904249810648dc1245211a486020a906c82110c1482603d82bd019148163348652a3ff0b0411151f1856e0e4a8f6c04f040d47360278026a2d7173c36e86bea28b0b6c1b4866d012a0a62894c2a105ae47b4124512785420744133824aa247031c05d8225002e019283dc4b120f544561aa87968ee7020423f877302f50b9607180a285bf0b9405c82dea213467c3ee510786fa0bc41ac5105813a0632879d0f3143a188c5ab50f38c5a187c50d50d5856e0e526fac3bb1bea1712866c5c90bc142fe38d8716824b03e40b0411f824a005408f50bd8ede207285bc65d10b542ce15e8392a15313c428a50a18ab24092847c5632049422e07284e0a0f70f2420543f98c72)) (q (ReplayFast.packedGroup 6 0xd7a99ec5f71ca54bde25992f6a67703fc8e853398cd2174c22f865093034ce499d897d03ea260299dc1ed03e2265299cc96312ee07e44b2533781ee0c4c096533584b60a52999c6b30d5a1ae40f082b504494cc6024809e9f97039c7e5532f8cc6177a996c6cf0b9224ac372532b82763db26cbc13d1b2d4ca62748506a64f20742da53258cba1a2a7e1c1cf1f854c8e0858fc8a41b48342da53218af6058a2ddc5bb0e2d39c60b9816d1ce14c7e1d085b5263b20843f0531b8d6a1af41995235a46a1ba298cc2d107414c5e32e8708a62b13bc28d531384e2021a1d6c3af07594c463eb858ca61f073c109530d8f760c0a8dbc6e5236e0bfa985c71d0b814c260e9820aa60f19940fc930586064c0e96985e6a3f30aa48fc47ab8efe1eaa7e1c22d1f854c061b68208a5ff36646ec81371b754b6e96d921ea5fb08bc83952fb8d360bfa97cc84b0f664b328c2d1851bcd4bde2bd85a2a5eb17242ef52f38f660c0a7cacf95026a405a978c35305f54bbe2308650a5db19b404e8498a5d70d9c1c84dad909635b63d982fc917722ec3744d6b9ad636046b4816f1afd35ae6b58d6d02e236b26b5c17302da35aa974c1f90cca179a396c72d243d459e1b391669113199444448698db20cd443452e7825e372a972c6d70df94b8e089850ca5c3141c32e903ea5bf1ecc3ed92d185a60e82965c22d045e37e2963d251254b4b4c17e52a38e364a0a950ce05026e36828e7c12f1b413b068e7813502763b028e7cee502623d923adc75b0435369e6d3812f1b21472636b8868a30b08b46fd516f86da44128b3c159030d454e3d982fe9d8f04d409d8ec6a28f467c40f510786c60eda803cef91e0e08fc6c14fd9a56e487a7eac233045e418a7e5c44b00d13f1e0308017044533e60ca8cf89f870a8c1054f8b8d721af40f34f5d820a03ec0c34f5b839e0abc10a4ed58a2a04823f7c043239d1f9e3f387ee9cff45fc2054e538972102a6d7c4871a7b0f0c2334d1f86ce1c5a0a7c56d029d33960d182b106f50926150824899bb06648b343d189f20f4435f494f816a0f0c0268026928f11643c0494389ae170a49dc36d126f06240c680f9238524ce1b19106925b24b4087811313ad24b64ca8111167d24ae42588290bbd202e405817892530d8c38b492789de248636f86be9207198c481491d8e3a461248dc03f00cd246636c83f892171a9418049098d321a6c95d490789ee41ec2bf490387b218942ef49018c3e240440d85e10d2e1a9437291b7060124063db885106021a6c37248fb8cba07d418087b70f72206c40385e10d461422478c65d0a8218841ed8ffc8a071a8c28185e491df20ec34948ed8312061c02280a291d7118424b48e98fee20ba473c8450fea11fa46dd19f1056401c17f44799f4211e2466c36d0cda027414c48b78092029a458c07d00f633da452c2c70d19226636392c6910f20ac41e487f8422427243cc71b106921de452862312a90fc636383f090e71b54434c71b0df91ffe066802b10c90fc6390919f05f9052e419869f0a11000e001814b12160c2c47386d1250a0fc41b792d10da21b04458890100f601e442588490f6a20cc38186a11a3e337467283090552074c0cc80f525450fc6001830b11ce22c494280bf016a00741f888988ae345bc02f43f1859e088c1708f8b211a0c1c86042058b1216ca0a5c00311ce0c2c38d887902961b5c37e83f11212241c45880bf016a004c00e889905c2081416781f1042241421f8c9031162030405f80b500260074319889911f60b842718907040a0b3c0f884c920cd052e38d830b04d9000e18580030e3a09b40a589608007052c001896084df09c474940038616030405a8077003e004c38d800310e61b5c941929311861bf429f887709ba0fc41378937123a250c49584e907ae141c75187ff234615c423690e884df0c2c38d88c3000621a4439801f00264a0c36b86fd10ee0fc406080b509ba14fc949836b0d921c14466888704de22dc950887f1251221e48d888710ff13a443f48cd9232249c44384c30b5e207469e8832911307c42f348878cb61c5a43fc6c500ee01e44308807030a042c28448738e361e72434c30b0e361e74001871b0e0a0c2c444888d2506230c29f88870d8a21cc4668869099221fa444c30b0e36030405a801b00264a4c461811d254a05244a18933123606f408884e309923bb2001d2930e360c2c942801f0036004c46d8003128622243ce88c31266047448d83f5128e06f408883db1dd1000e38d887900fa01e403d80030036004c2b6879d023a4a947ad887291bb01f403d8655018202fc03e807b19f5236e1b5871b061602fc05e80b5072a0b841d948c38abe4a0a43cc0bf003a088a43bc07d00ee21dc222843f092521de06080b500fa01dc00f801307ea138c249456f85f61afa21ed20d0b6109be26183d721d109b62ae928282970c2c942807d087a09b4773826f10f223bc2b7814b11e21b04382807700f205243848777115623a40408e5302f604bc0bc456f919e23b40a4807d00ee004c03d80791f9639ac040826b11d247247e1426fa50a0c2c21e8ee70ade21dc1378661119e236c36087050e121eec965921e84df1b0405f807700f6007403c814905de1c147e58e6b1eba09bc38487cd06920c1c1118fc690ef21dc46686c10e0a1c243dd88eb111d) (q (ReplayFast.packedGroup 6 0x1c22a01c363217d50069fd8c80a7ff16043578716a7fb0d8c178837d06b54fee2a193f9822a4e529fbc04701414fd60e08fdaa7e74b4c18053f1858e0a529f7c543272b24249ca53ed81ca02829f5c8070a194fa60f482fca7cf051c79653e589fe057c2c053e380fe0a729f0c60f0dc94f7e3dc87bb100e1c2434f850aa7bb3a9428553db8d8e383281fd03f0a194f66178838906b14f5e1ac81a702c54f563b787daa7a745e42f053d181360a629e7c6db0d7d4f3625484e2a797487c17f82e916c54f2697991aaa78f01f489a85150a2e0f0c9e2c117004d4f0e0de920ca78306f44dd53bf8aa2154c61653bd818a0e4a79dc3ed1e754eee1b490bea77303e408d53b78d821b0c5ab53b5899216d29d9c2bd2763069c1c853afa63a0e829d6c1471c414e2632e9388a757008c00c8120a7530ba418044d589aa03229d3c11305fd4e9636487190e2d4e8e27c8026a48b49148d546e782261b9a94dc7050d8e197494d53a18e0a4e7e363929aa73b142c9cdc807105d4e660a48994a72f069407f8162a72b46ac9c9c84b1d871ecc4008ec2a7231a9c284538f8a7e4aea9c6cdad0dd14e2e30f868ca713187c691538790961ba297dc8330e42212c8cf92fb0dc94e160e0817ca7071724306865d255946968d2850aa70340fc285537f90761a2a799cf330d023cba864d19f0605431686290090b564322979d2f310954df601382f926f713ec35f53799ffa212a9b3c6b90252042299ad10907414cce78e8f0b045a3bea673cce71db14cb600c8206a6430b6c14e50bf8d9242fa272c5b509ca1ba28d6ce21235a211a989c5b50d0e0e8297cc04f09314bde26a92c787d21262947d2f9226d49467889136a187467c17f50358d821b145a14fad8a82150c6194fa185a641c27aac84b0dc53d3e28692b706053bc60e081769db33bbc7a685ab1ea93b0e2848ea58d4e0bfa6f6c7051d49348e91686e899cf14fc67385a70b5a40d42828ef099cf339c88d85a9206134863688afe99cf14147a785a91dd9338e0e0920c9967183496349018c1e4cb2124c0d1049121fe32e89008c37186c43f47738cce1dca4a6c65d1d8525163359334928300d4989414f833a053a493c6cb124d24f60198d208b27068c2c9493983be4d9a498c1a925ed247e0d49320922f18349284905835e0c7a0e1c0ff0385230607290c2917b039c9474839819a20e245ac5f3266509b638c826c866306a4198474b85761d2a457c6a30aed22160ac85828ff305642c086bd06bd1fce2ab90d28f3f01c40398e2088fb12ec23dc2bf019109e626385ae814b238c45a865b00ea01bc039866b08f61c0c05288bd128a1fe40fc83dd04f21fcc23e40a591c6247c23d8ce30e0a19ac3cf88b508d21c54386807500de01cc2bd8ce71a4632cc44280a51282038c1aa83b68ff319ac32d806f00e622f44a2893103f23b6445747f38f4e1fe223dc8e30d8e196c7d088e3116a1c3432d807500de37b423e847b118212f445785c50fe624fa442c65b0e1a238c45a806f00ea11f46f688c108f612f426288af0cd617143f98917110a24e445c893d03f2043c48048af80ea01bc32d88b508f612f46f688c10e1a4b023cfc6c70cb601c403789150f3e19ac45787090eee1e9c7d68871037605e2457c65b116a1e7c335807100ea01bc67181a906624de423e83d3120a1e943ba889112ae05ec1ee810b0a3624fa3cfc66b122a162445a86c70cb601c403a806f0f3e3eb44a688af108a216c3fa91a31bda11f42ba88c107a60f7445e88b90aaa42a2457c65b0e061c1467188bd02b222ba3cfc5890d8e196c03880750f3e1e9c3c491a30e124ddc2ba8ce31292339e0ac890c99c701c403a807319ce191c67149418ff21fd43d38940a6f31fe43d38904926b1c0c4a447f387ba1fca48fc8e3116a196c48f88c11bda1fe43d38934928319ac4a053778d8e1c1442249418d8e196c4228705115d24d632d866b120b01bc03988cb126a255a457c06f00e6241449a88ae923f238c386891f0b8124d60fc8278923f22d432d8555126a25043f9c53f00ea01bc2ad891f098a0f5c23d87f310064b8a4a6c66b1189250629f88b50d8e196c03a806f07ba11f43f987f51006141c34f8844926b22d4386865b00ea01bc039866b117224e40fc82790f4a1fdc23d84bd0b85230645a865b00ea01bc039866b118225340fc82790f421e7c3d2919f23461fdc23e83d307ba24d44a0851b02160c0a4a0c07100ea139c278857712814dd60ac9348922f159c2b1891f07ba245a45ac95726ea19ac45a53758cb601cc03781f904f24dce3d0919f0f4e1b1c17e86a10e1122d633488b4a6e30bc41954ec383ea3b0a9b7c61303e21994866536d856a08a29b5c8290f1d4da607b801500463e9c1fa53678622089a9b2c1d5044d4d8e32e85dea44b489432953618d26489c374535f8d7a0cba9aec0e501494d6e13392a6a6b312ec0d785a2a6af012c091525b90021422738ce7124b63f029aac0eb0b7d4d36310934c986f188430b862b190d296661b86150c5a296261bca5b0c3230da9a9c0e705c54d466e58dab025e365293dc6df24f54d3e9a68c330c5a295a9a6c62f0c562a2a529c3dd07b6294a9a5c1cf055a084a3ccc0e10f314d262788580a68f06a4092534581a6128443253438d7e0f1c9a0c5d1004d4cfe1ca839306c6) (ReplayFast.packedGroup 6 0x154461e51cf8b2a3cb2760cec11b82473c6c5532b8e061c145e550b58db64dea858c07900f60d7a82ec70f031909be858826f20b922ce44a805d1165418603e932a9d3f06bc1ad4e8d9d1a42d474f826b20d13a36746826704e23a5a746ce8d04d24182aacc3410655555e1b88afeaaab54c4490550982ae5422490c4f71241554e94e8582aaa30acc15c8652aa9f0acc13144dd816e1372166c2cd048955360d391c2a6570f0c0134da99b523bbc6c981351d9136a6aa5932b1b51552e09781311b910f3e1e78466aa9338148638233213540d63639034aa8f0b041125545896e102aaa1cbdb06e22e4aaa0c1530b0154fe36e95310d7d39fe1e08e7eaa3328c451f837114a146b60f691ac9fab54646e98fd520a554f60f68240aa7702e405b8390aa731b7c9bd4e0d8d8251ec706553185e654c2a9bc3130d7d54d6062840aaa6714bca94c5230d7d5466a949518aa630bd4013552f85860892a96d09b20ea08bc702552b82ae1612a94c239045a377aa93ce09219608cc84e55258dbe13ec17a86beaa3f408470481351f39547689a8027022e145aa42d51f2a3a52129c6c2eb2719548e04e8494aa431b1c6f6551f987631bc2a08c84aa3b151c2a18c30aa3743848638399203954668468fd51be5545e17d83c6aa2b0134090551381f603f435f5507aa0e423411b8df282971b140a54b6185d60ba45b0551181f20622a87c6f921d1543617585432719542e048818892770324048893aaa1313fc2c05507846a08fc6ef550584222bd2a81c5412231540619e83b09d1f0dfc74754ff8cd62472a7ec36d01220b6c14c54fb8a9230aaa7cd1a50ae550d60fc9434a9ef154c5924acd8a96154c56654f58db61822981d30305f953ce0ac8584a9db02e405b8392849353b456c4037806e0922a70c3dd29c153c62ad886ea9df0cdc37e541b83f2506aa76c1f114d153ae2c485bea9cf1b54a7354e983f22cbaa73c7190ace539631986faa9c7159c43754e187b6306aa6fc4d7099e0322a6dc2e929b64f6aa6ec10b2919536e29f94c50a2d4d061739194a54b4a942f045cf8db61afc2e7934095b7152c56d54d987ca146a8eac04f23a952de33294b6a9af1b0c9c454b78d8607e4390882b233e0c0c17e810b0d4a52dc28d54d58aae3e9aa69c4f90b9e4f3aa68c4f922d5533e95b850aa937526c3d854cd87b63072a65c3dd07b63062897c8310f2644baa64c0990319531e4158916a98b042c8ca54c3821623629d3c2e9274d507e0fc941ea89b07d4a2654c1828e061a47dc62311f552fe969894ca97b18cc41a541fa83e2a8aa5dc54502264e46390919510064e42346c2d30d1952e62af87008d1b188c346531990661f6c98c54b787a617923d3c7a71061210e4218692910f221c349537f91e24dfa884d1b122120bfa3afc7b30ebd135626684d4a567056495954b582265232a59c4c720e12afe55f81f1148d52c61ee9329295f4e6c2f354ad8a7a52ae25b85a2a953061c0c494a7808a0482a52c2e91d7d137606284dca947152459454a185a20b3c522523f838e48fc384549f859e1a32a4ec2cf26c1526e8d18572a933005c0108120a92f132460b54958092062a859c35f21660d6aa49c2d10d1920b6168882ca923044c8ca548f82260c0a416c2cf1491052e2d7881d1002052a2f6c851105a17b275cc1131d7152361749194a917071c1d0547186fa51c2a44ceb30f760bf4350869b1c19521e35082fca90b31942a68c24a90715446324275859e09d294fc07700fa02d4060929ea90301e4887547fa8ee0d62a3ec063092951ee36886cf172151e626384c91645505e2639416a223131c3454d238d82348a887c35b06ba01eca3b502b80f201ec1ae5027a04e443c2d6902aa04f16a42d39026a21b40a488685ab222151de17b82f9004d465636391949d672154759547581ca138aa39c62b0dd1505e2a794169d4b3a942b954718dbe4dc2a37c53f0a3951b60f682fca8b713bca2d546b83da50129edc6d127b551a641994678fb60e82861d0c30d2a1a8496e4d6da286212c3528d6ca54b1a6c95252f3a5e61ba2a32c1c10b61518e0de8176a8c31b1c3b88777233e1c24a2fc6a105fd51760fc81f51405516e2ac8514a8b3467c48554578dba174435f545583f207d4504545381c6027aa28c05d0289430e36090c2a89f1b047064a418c4a2902a26c1f914013a2e3608e8aa89714fc86954498d760d62a23c1f1143d5116313897aa88713c428a902528830f0ca1fc04d07e5430e9ed87210d36430aa1ed3db0d9e27c2a1dc1ed150150e61388aeea86f0f4c085851aa86b4b54181543385e20e1c1ac543189e250be027804b0a3550b636482f10db21afaa15c6c7106520be33288328f831f0441749fb83f207d44fd52bd822a4af2283c54107b6141aa14c04f07e9509e1ee8ffca84b044c9ca54238a862e12a10c1ed14e14ae695c850ca7d74fac417541f83ea282aa0ec6d9066a0caa90cc5c90d9e48628dac36f2369506e0fa89fea8334b4c1815417838e4832a0ac2f128271b74197523f8fc648faa08c57d0d7d49d63629274a7ff0d9c0ac93fe9e9f04541818f4f0f720f4c3ba849900fe05f2a07c1ed0605503640487630289502e18182ff0d4e1a6c28585db0dc94f8636793e0a813150c9ed540783f2501617482fc8ff30d9c3fc530da61a))))) (q (q (q (ReplayFast.packedGroup 6 0x322b07c6272c1d116633682d92b0e537c22c8494acaf096c1b289450536038c050538b8cba4e2a3d3c66504f61e9c2f25655858a194ab20c4132c81594e22d8650aca3198c6b6564f81b2035c6974217839e08bc10b4ed78da23b5ca024a9d94322d3c0f88a9ca8bb19741698886a8775174a1d8ae6ac6707d44bc48e98cc611fc47485e6ac531a9417e4cf38d9218da675c42f0c7d336e364863e992b58a429f87130e161b24099813d027e58cc2a5855119e6336c67e8c9506820cf418b83b72326039c67580692c9e11242e2564f8d96318453781f51679590e0ac93fcac6704fc09e810b2c661c4cb27818cac67590cb19564fa3ba3252b26c1f52c9719742f388310f76521c8be56498cba35b2242c48501ca12a426f56178cca585ab23c25b1265591635586af0b4204ac29e56438d92152c0898111132d59066a9804f2c6958fe15782a31a6d58f60e7963b85460852b1cc48b1b1d58de32e85c925593c463688f1098c7279c08a8c629f5b31a47d68c7e985b151cb1b4c21985a3eb461056378a9a3182b1ac6cb22e158ce36486cb1686043c4ec562f93b2044c4cb5629ac52152cb175631822a25d2b17d62f0d9258a40898a1cac5f188cb1486c90c5a044c5ab562d880658ae3648a8eac531b2436596290c4618b463456298d921b2c538861f14e9589e36e8332ac4b100c31f56238cd617343295621a45654f2b0fc371068e0e6c12393f0ac3b1b2c8a7561baa26009ab0cc585268e15fab0bc1f91ad9543ea879118ac2b3ff47aa561384ae4622348c66f0d2145ce00b9172ac23321c7d3560f83ea35b2b06c7030e4154e6a9c8026910f221c2f3560b88c2221274fc1a91d3d461627b83cea0b7416c8c28ddaa0b7416c119822f20d5416e82d82392129582616989fe8f57035c15081d1005e099c11c82d70f5607f2b03c5ab03955806012801d002e0d9ca3f556b8d961c5a3f3c3d911110f7e1df84530fce0f7a01ec03d2ad52a5e55a8a9703ea27e2a08c4ef1f4e14540268c54a57f3f242aa8c87809a1452556d41106bd247e36892be8b9719ac12d835d06b21aec082891f0cad0f56b008aad190d003e138800f000e1e1c3a0877f128207fc32e85cb07aa4ab2b02c485008a4102b01c0f901fa1602b00c173190d57fe0b9816d1ccd57f6066805e8e6b0d1c1b88734abf757ec83c90cb045a4272afdd5fb047608c484655fba0c608d482955f987b24cbaafbc6c5106557d638c85630df539ae7358e3aa54300640324ed19c963b6c0b78eee9cd73b440b78ede990f39f40b68e6a955b05c47dc4a8f955a321c545860d151d489e0f681f116ad3e469138692955b18b430f861515112a5654a8afd03da2ab254ac1f503e22a52643c6230c32321a4aac955119207e446f4f7dabea4a826cfcd9f028204d47c84d9fabee367a6cccd9902823df2afbc1371bf136666ec81371b3157d60a081351f350c761148225063a0782af9c703232957c68ba923aabdf19dc12e8652abdb0dac0c455eba23e098aaf4c1a706aa0012af3c56b02c55796a89811aabc70ab441155e1816e031426f55df8e3a4b02aebc0152bad0d261778348abbb49fc499833cabb706a40b055d983a2099c89455d780460fcaa8bc0250046545a0d8c0e9036157560208206aba70db433593a4aba303a422484e3238e136c2548496a21b1c642e25027a04e443215dc1dd0576088aad3d5a70452040c061812cab9f00fc62a55cd807e0482ae5c23d1b095726ae48c0b037a2702ae4c1c7037627a2ae3c2b924d6458aae2c4a7094216baae1c4a70ce557062308584ab7f0b0c11452a5a34246e26b6cd6d0d2e4a926b6cd6d0dc90826027820893fb27f43118ad4ab7b1c64ac154b98dae52e2937c61f0cba1b0c93786970d2a4f4aaddc4b308cd56e635e86b70a7956de56f854515d12b6e2a88adaab6b19a485f55b3a26a1452ad8c4650afd56be15e8394ab5b013c830508b890a422aad5c7190ace1bea409c8130ae556a638293c28e9b014c3a655a783c2089a44ac07b00ee0a4c44a527d81d206bc93e41e584c6079432855a581ca12a424280a10032119a9bfc4c90cba4dfa7bec1351ef9568e06b805eab4316242d8559f83ea32caacec5cd1d8911e632f8478ab37056435e835aab3346840bb559786e25642acac36706b5564e08a92ccab230bac1a4558f8aa255da913d2270dc94b9e09892e68e631cc4371430985de0dc41844e2586ca3892ac6cec504b65122762c66b1d89562e302952e8e4f073c393934aab071b5cac14377813a0ddaac4c71d0b8525161b28944928303444a048eb8cd223aa49ec0cf12794ede36393b6a4431b049105335a66a487a417c6c3105d40fe362903ea4cf1b0c933558785b60b640645585837646a2ac1c55d0df5560601f8064aaff045490f557d8d0a0e82abdd1b92af3468490f4f119e221b92abbc10f25b946a627481110a1246a48dc532181224c82abac07700fa125aab9c07900fa1612ab8d07b21ce12421c7c129071d55be094832eaa7354c4a9c556d8d7a3ea2a40c36700f201ec05e80bf1e925202ab5c0e1014555a635d86b30659559e1b5818caacb16242e055638afe16143c081a9019113d627884f5238555860c6818901f2484aaa1d5431829557e0138155221d55760aa8108a0ab1b7c82a555ba11238bc11790aea6f7) (ReplayFast.packedGroup 6 0xa9cb478e3e80135a5c6b48009081a5a22004d6a71c92002424f8e4d2d265a9c7248009093e39340d696a91c650026b538e49091e114c71b96971ad2002472181ab1c661634b538e49091e082c71d818f016e04dc72584352452257471c8fc31c7d0026b538e49091e114c0048e330a5a06e47254009841638ecb538e49091e0ab4004458dad4e3924247820b1c7601c40568e35034a069c71980091c85123e06e8e3688a717a4b538e49041638ec2478d691c6e390421b842b086a393c7228e4b0bd616b472896a32d4e39241058e3b00ae063c22987fd0e9e208c40b87fb099611a48b0856b0b42163472647fd841638ec154864d1c79114eb538e491c8e11ac1df84cb0ffa1fb42294e41818a02dc950840a891f17a41058e3b031e031494496ab081641ec1e08e471c8a01d4018969f0e9a08dc720848f1c9d4a2610592891c755aaeb4f820b1c76063c21984271c9e391411b8571006239443a696a380e601d471e864d1c8d06e60dc96a31ca15aa609b8e36ad4f5a5c6b484312d2e35a4b44c0b700d14a2615692891c8515c611b82af0ae14a260d58fc79f8e38da2edc0db1c6d082e10596971ad25a1c2ed420bad4238cc05b8e3704164a24b445685ad0a390a944c0b725115a962fe8224ad435a5c6b456899c9e38ccb448e371c7e04dc72581b100153f1e09a8e328bb702dc0618fc6841704dc034844b1c9506e672580b701865a7c6b48e3700c204dc00b8e331c8206e471d831b044506e6725969f1ad238dc09b8e33034a38d40388185016e01840208e390086063c15681cf2d42393c2ed82312d4a082c0dc8976ad4b5a7c6b480b71c9638dcb508e4f00d203142f484311c921a248b18e3ead4702dc71b96a11c9e05046b4806908621d6ab50c1411ad210dc034569f9c96050471b56979c6e050472596970a5a38cab44c2b5044a38ccb4f8e491c9e1814b44569f9c6e06c4b4ec1371c955a6e21b8e4ead3310c495091588eb719f4724419f8cfe38fa006c4311c91002e3448e488013067c02a8307001247cc394920b001a086a004c00900161d6a3c2c78500bd5a5e09a8e36ad2b38dc6b481411c955a4e2928e4aad2310dc2fe912308155a3e07380c884331e1410c528185460aa471f92811c7947361e391ccad1b1a04724568b81b2017ab44c67d1ca15a1e18d8e40ad0b0c54720406b877e3914215806aa61301cc98456838cfe393a391c235045a08cc7278e391ad21a043918e48acd708b413388368ae317acb3580018002002c2b85681acfe393c11891931c7159fe21b895ca51b000c33e867f1c9238fc15b928c8beb1f1cac845ef8bea17bab3ec429267959ee1b68091031931862a5855118c122fe1ea88beacf32e3c607837117ad59de29585210d7d59d680e8dc102723d92b39d137171d59c65fc8c0b0a86305275dc139027e050475d4cab9a16342423a8caaaa4f0d94a934f759eea09ac1338e5a9eeb39541348f74ab6f150c58c8543022a26e258fcbf7137e045458f4adb95b656da29dc53b0d7d3ea6a988fa8acdf04ac54dc6df0a7925fe54d897f022625f254dc10f02222a6a7a1cf951bfd11ae2358f4308e23922235c47508d6391ab36c0190815048e0268122acd70abc11b8748998b1b241a08cc4acd332546b0566786823ea2b32c6c90672350ab1ac0492c69414e8299079213a08bc7045053a0a608dc1188dd2a0a7414c11e8ddeaa4f46240d38358aa0f541ca9356638226554e0888998a0b707a44a25051a0a2071c0de896aa0a329240dd89748617168c18580c89da704140b04ddda0b637748288ed320b637748288dd0a79f03a4ac053af97022f041b88bf8a3af28444fd8a4a9dc31b5c2ac86fa9bbb416c11d823d04623772769c2351b993b463828bae9ce3071c9d785b09adf039c035495d81ce01a24a9c017004a0fd2459c1c12371228e27793ce9143131c2da489d822a465244dc4e902221422446ce711da121f608790c290f7196c458400392a6000a43bc2eb1d7d215e36094688007000c43b458780ee01ec881430b818202f403e80792aa5000e45180030026182c03b8079030a006c10088570ab20482100c70f2569000e36a9663017a000c467855909de5044a56411d80ee01ec386870f0535000e00180b5017e0b8c00196630026006c08e887b0616100c00e8207002602d4032807700f60a4c10088b32cca2572185c07b1da63b8443e81c71119080603d8077052601e46bf8d811ade475c6b44003803e100cb3180bf016a01f400d801300f6007403c860b10d21c6c439800300ca088c42b830b06be443c29085250ab20b9c1d3858702424ad496c887b0402226c8288d830476362244dc8971142226c75f889caccb09ac1348ef8acc7182cade8876acc30d8c85852c98cd622c28a7c66d229d000e1b4836300053ece80a81351f2539de9648ece82e339dc7d981711db9414611b823f047a4142b2fc705038251a273cc2f1216135ce03d807905e246226b8c1711cf135be03b807b1ae2597c6b782671ae5597e134826b1ba1257603b807b1c7a38e41338e3e8bb738e42ed8e449147228c4ae48ad818202fc03e807b115937a603d80791b9f0d8c1ae4d719ae2373c1388de89147183430c88a2a1cf41ec8738494acbb009401182faacb7008c27e95db8b0a576c2bf565986ca0a0415b835f034e)) (q (ReplayFast.packedGroup 6 0x1884478937f22f649d49069071103a57140f581fb09d613b40e481b70596477a726cf892371392e07c81629c9301149f64471a07211c47424e47808a0282722c75f243d36be43e8b2e986f195c14d84b51b5d296661b8a588b331664aa04dbf8cd24bba6dec02504c60afc99c45e383ea178c1814dbb9b7636f46df822f1ff136f611c822d1b7936ee7f68dbb04663faa721c04100cd3906382944e9c7f19ac12d8365053538f636391549c774ff4499837d01fe49641994e3987ba4cba71bc3ed0a3538d634e91429c6706ec08793349bdb0db40c34d698d361a5c63b8b4d19cb29fc0fa94bf05f9178e96985e299530b3ca9e4b3b8cba583a4c8c05d1c1122f60888f78916b008c00c811a914b0444089899290bb21644e9810f1675216608881131321205e26984988ffb2d4c6f68bd28ff754bc32947f18e3a0dac1da47ed8b9a18d21d9c6c90db21c6c43491b3283a0cb41d988b52a511f4e33684de8f1703ac8b247839efa59d23b5c2e92aed143608a8fd90a191d968bb946a8eb71eec33087088e9f19acb1182950cde22923a6c1f5150d1d26335825b0cad1c8e18c83a90725181e47583e50c03009c2ea82610bb711847e645a781ca027a2c8c09907da125a2c7c66d2a45127e35d86b30655114624f81a31045053608f8ec0815f036c057408586d60eda003c49f01a611b42b6814d0ed6479c3f8874508a2001c042457181ba402a29dc04920c114c633c84b50cad115e03b836708ad123e071828124a9115e04c955e88ab116c229c6690f3510c6243925686f707548e6400980125a820f0c03108265a2a0cfc1d523d901ae26f84e30cda2472006c22f039e00bcb4581ff0f061cf2005c1e1044900262988e4f00d639442298e3f001203a4005400980d639442298e3f097214c472780031c6e0024064829f05860afc1628e3b1c7a390c11a81d3033e17a410a920b0f5a4d6c71c8689001a48a20cfc06b1ca2114c71f85311c9e067c005406b8a62393c03585e9033e1d6a0d5c065224659b20cfc0e92d3102be15391f280d701ac2558e490a621152035c5311c9e01ac0578e3f046a08ec71d8e39029f0754aea40af80d614c472780030012039c93b96811c7501ae2988e4f000600240358e3b015e38fc0739276815f14c4b41406b8a62393c0cf806b1c9a38dc0cb84a70a62393c00181ab0012039c93f8e3d23f24c243c5848f102e3924218859109c501ae2988e4f1c6e00240358195251a390a035c5311c9e067c2988e4f000606ac00480e724fe5a3c71e82b723f2390c3c587d3102e01ac183814f1c6501ae8fc878b0fa61e1c3f680e7015e002442e837b1c6a0d0c8e1856b0af6391c252806b08ad14c62988e51086e4cf400c80668a6359fc71f968d0a4711240dc446b80863fc222ac67d1c9d0d8609685230a5e54da128c3c12cf9082e0759081075a19b4170414f815e00240968537060a3934672859310ba0d0c2b591c31c69040e075820a816304140838538815f02bc7198015020635a40588066820702bc7e340b1886a5a7471b40af815e03bc65480ff0202040c71a8071016211541288e5105720b1415f82c31c7e390c71e8e3b0bb60d1402b85371c9a14ec723814f09461d92128c0b102060404654846b1c7e0acc15a8e3d1c7609443c383610bd247e4b408d69046e17ec7274361816211ac71f82b51c76015c22a80ff1c6a01c405782510b1e491c2478e49056e390c1598e3d068a04041b080c70046102c2178e4f0bd62f62128c0ff1c6a02c42358e3f056e390c1598e3d068a0ad471d81d3015e47ec128446b820604040108ca908d638ec29c8129044d11ae39185db08aa02c406380ff1c6a01c401185371c9a129c2358d690a6217a42f5969b081514c62ed80b91f8638e433f969b245111ae22a80ff1c6a01c405780b1018e040c0808023195211ac20691811c9e14b420e8e4a88d71d243a685710bd200c472790651c89115607f85a71c6902c671b86011ca2163c07f8e35032211ac3008e510036002422a80c9019602c471d805700e202bc3a888190ce511ae3008e5108aa02c471d80ff1c6a01c408080af004617a42f5840b1c9e14b4298840d20ca10bc21b8e4b1c9a3914724846b1ad1180622a86791952040408186028b4f064471b4455816238ec2d380ff1c6a12dc2588e4d033a11522d3c48f0b4d1156723849b00e202bc02b87530fe211542b684b71c99115624d8023002a115c22a83bf08d239141f9842b084e5a5229dc6490a75169e2558e488b1f040407f84a70a623932058d687016114e630086070d7d02c60108222815f02bc14f8021044602bc0588e5105625a12058c0af053e00843028224815f38ec1548e3d055a390c2d383550046006c00a9477055e39440108ca90c9602bc72684fb26fa14e408440af9c760aa471e82af1ca2193472382ad1c86169c1aa8e35068638dc2c78e49016202bc07785ab0ada053c988876a8b4f38ec1518e3f0012006c14f85a7055a390c06482a91c7a0abc728802119521e5c32582db2a4a0e2a2d3ce3b055e12e4728458f855e394400484af250111ae02985a7093e123c41187fb10b211ac23491610ad6163a2c6c5952385132e11995a288d7123c25e8e4708d6127426544538972002415c968f0026000c45e8e4e84170ae490b41b981d201a20d5c009053e) (q (ReplayFast.packedGroup 6 0x161428d83791d82471ca3e4f939e5240540978f92a06f13dc97b840a8b630d941b690370aae1c3c81794891dc2197c1b4902502164cd4b01858918b22ce462695c9176e15442d89147243d40de38794891dc2197c27b836d06ca0da4a4994430a7e1554a58851b0216316462995c9183a2ce431290370bba4bcaa58c36906ca0db4a4994430e1e522477094370a260f0c1f9804306823b02a49c4f72c32576caeb851aa9130d941b694890aae156431f548989ee14548129481ac3210a4a21546789ee3cb41bc8862a8af26ec08a8bf4a86f14a41bc8f2ca80331aca0089eea84f580c99a4f97828e3e5aa0ecb0b177a2f344d793fb17a950660828166a7db1984a4953df8cc6509a71dc2f51c75228e36588a288bb1174b2d45cb86ca172a990c36b26414f46075810ca4f301dc93c45d18ba257ba845c02b2bf9007e254908a8027007c00953cf888e4f3a95fc4ef257d05a60d28168a7470394b1c537f86ce557a9bcc6c729113ace3608eb2a6bf1b149ef535b8e1e40ba9acc66329614cf6099954a8027004ca4052f785e6515a4a1c71d1285023e04792f688f7194432b84b908f5443e1b1910e8fb3012c3ec53358236047c02690a8a62301241e1848707e54c260d39208874b0e941d58716a6071ad49af5301858208a28ecc3c123b14bbe374884b1052213436090c3286e0b2a975c6c1108a20cc40d884b0dca1a5c34d85df232a0f4c08585189d170f742a1961492071b043908e8b10561a5c48152a1a6f21ba2946c1c1263d4a262ac8e569ce30b4c73852818cda347a93ec2c7010949ee336835727a251da93bc4332679495e311904892573a2c371869d125549563198872a473411437c901aa223197c8884df58e3a0dac6fa87f0a46f19b4b0e522f89d2252c2b9810b2981483eab0829c917b1b1445e51fb8cda3c628f9c6610e41184636186110b92198c8bc95f884eb198413a51ed822a05da8efc3ef07ea012424a502383f232ca7d9c5e125a63e2a7cfcc7b029227ca176cfb31bf907f68118f9f026a382a086c4af09c5003e11681cf00ae09c401a806f0f0e003c3a0877f00221e344a081fd05da197c0869194a34b19744dd517daac6118c064917b8b4255028aac6c90dae461435f50058cae194415f86789fdb144c7c34867809a219a7f5d65d212d079e13081e68ecf01343b34f8b85d60c027c4d41921993e0ea0c89169f0307d4a0c894c9ef30cb419782c100153dd67fd8f83026a377a7b9c1a707253dc616990ca9e9315648d94e818b9238e272dc6c51ef1395e2778fa70a2a395602683c107e537363348d1e9b3b1b4467dc6c1245d210e0e08842972f41c441985ad28cd242e0fa865d0d8a2114390917d1036467c282890b129924160fa849e907b13dc7c6449f8d8e2114384881b0f76127a3f3c66503f220a43d9849fac521782187c5db0d72570216ec0b3172d09a636394ba849f127c3044185831a06141b384f48197093c3658711058a06bc8aa80cb06d6063407c807904d20b744989515092d0b7638586cb0e22537ca788f87093109a613484030e5509a612786b10e223d24065836b031a0b140d7915500f212ec1348931242a136c67d81591b8a0b7448d80ec85bb06bc1d395870e9649ea134c6cb0e2203e40d782c5097616548e1835522f633ea127cf49058a06bc8aa80cb06d606340858147097619bc2c4824f072a37140ac835326b21c7439589290db6196c33482dd0d7e228c273851f230a171425e80eb09b21d241348c3518d6314c1878c7684d31c7408582692b063e24305883d0ae6203c4158803120a30946228a770fce2b82482c50b07ba533241ecae518be53ec7464269864609a4345883b107a203442685731ad21b92134cc7b187631641348c6e8647188430f8c3a861f0f5ca7c42698ae60f648d2424f858a06bc8aa80cb06d6063407c837d2a9a3d2403c872b05ba2484191830f080e1494aaa803f0f05032e065872a842f126423340cb9e9224140d782c507221b7c17891df0e220b7435f82c5035e455403c8905072205640aa835506ce06349ac8f4923be0bc438894d10cd21c34065834302d6147c29984ef0b8a49f407584d92a2a3e2c01380290096085c18a8782842f17a41828e55042e093c1348135026e37c2134cdbb14a64012127c24f1b3a03541348d9f1fd936766e681351fd5093e13581d1010648dc12742179eea020c3a1873f2416483c10b80d51ee2093a10bcf731b3a085c7c04e559d02479c72b8e551cb659ac72c4e819b76294c74051e7826a04dc6bd4f8b843e484c7c551df858a06bc8aa839102b24d6448284bb06ce06341aa815505e201e42e689270cae45eca6f9515093145ee9d58466a2ab0624af692ea9e9306bc16284bb0772482403c95ed1e91448e0878113136940e642383032017043c08989a89ff30bac9814ff189e21184b0c851a9f8f17e4adf4a55953604a491c4a5394a629545324f87809a4eac1fa4f7580fe3dd47b982711f0d3f0e03f826904dd3e260259213023e008407c930103112cae5958e859646295e1ee8b2494ab295452983d714ad294e5298a549ca3012465049298e3a24a2727c37117c923c606d8399068a5762276c4a908cd13ae0c48045030d0b2e390869d0bbd07ee07e93a283d7166c25585be839319ac9dd41b78a821b1c26483db0cba) (ReplayFast.packedGroup 6 0x1b1c284417986d20d941b680b1040a049436686db0dbe05e45a989e917a631945b08705113905e613f903502f21c149f38b0e82f305e44e08b21257a2fe20bcc179133250244ed4179838238347ed8543275d0496102836906ca0db4058812504fe57240bc837913d226cc4ed870504d10de608f810f197a16bc632854b117905e65a98b0f168a1c142a185b0824b13dc09285810b1248f4102836906ca0db405883790d8257240bc853f0aae1ff443e8b53161e1c1421e47fd8d8227a44d989c1139a1c14a0b846113a105e6ae4902502161b042c487fd16a62c3c38281788ffb16bc9d08bd28b5f154486145098e0a0dc47ed43798b1227cc6428b5d182a2f6c0e086c705d61c1421e82ab8a7e531481241798aa210f2092c50906da0d940929347040a02c40bc8b0f17a626cc9f390250a7e21f20bcc5090d820d941b681250b420584077857b268e16241bc8147040a0da4058870510b6480c0bc8c0b16425484ac882ab0b5e14fcae4843c8b5f245460589c10d8221843ba8833103a40945fc9671224647b49ed8ec90b5e3d140ca81bf228d05e605885090d820d941b687051066207409293470b1205e45a9899928ca14fc2a19025168905e638285090d820db4092858906d202c40bc853f2b9210f443e89e882f31c14058836506da142444c81e90d82216c90181472b220dbca90824705d604942d08ed3268e0de427b902502f227a411089db0a865334a1e41798d8221843ba836d113a52c40bc885700fe0b1c149450986da0d9409293470b12051c1028369016227cc6428b5d182a2f6c0e086c70e0a10f4430853f0eea40948f68c6e84ff27cc5ae8bdb18de1c1461e412589ee0db41b283790a7a049421a855706d208141a0814c824b0814092836506da1c4c27b83790a7a241c2e696771da6069c9db8f8d09ba0b9c29f814706d202c4a7c83110c0a588c123827f0ffa43142848eb30f9a0d2c5878bd7163b583c51f450995260b4c60a41f383e6021a0adc7132911049627b836d06ca0de429e820506d21c4c09280c3016e056c41e8509120e1734b3b82fb002e447c8ba80a1256114262ab8435023e1422473c3710691049627b857f06da0d941bc853d0e26049476986bf06d208142e6907b086a142619d8ec088eb1b1c08a9389136108861b889a2840b0db41b282050dae13dc8e785950aba40da102c36506da0884058836911ce2c3c1b4836506da02c411088e70e1e46f45e088e7174a1c3c47389b3022a1b1c36b84f7040a2114430889d1036201c35286a70a1214fc37d860b04d22ec471c8bcc840b0454a3086a1176e2f4c17f81c11de21ee49af817d028e208423a82050b01239e38791bd1942266438288e7168a1b145a981098212597a473cb1316322c5436288451036239c58894bd106a2c6c58e860b1d01239eafb881d0d8a0f5c2618541207e16d40b988e6994332848dec4f728b6236477085592901328638292f7273d1176382943684431b5c387822108ba328437d45b18d8a57dc40e89990e121ddc5a981bd022246f42d88176a7231b148059390917b043c45e86a7232950de1759490a5ef043c973c11313b543967798d81047e3b8a823cef325ce3dba809d013201a19fc82350138d1219f480950df8d763de222ec36506da4bdc22e50c1a1be430434090e4a5ef156408f86f9286e0884aa08ec0994315742ac89470dae13dc1b683650e263e34ae085a11da6058400a8ca111d6465c04a84e288bb08844a3845d09ee1c4c97b85a12b823b4c8c052f789ee4bda61ec115273d273e36286c7142908864a3870f297a30f441a410985a6287a058c36d06ca0da4387865f297e167c0588109297a20d461e8a6517de19741698bb3139e38cc5994109a97e16541b681090cbe0884a3a8c58a6f7152c9bd5475aa462ce284bcf311ce3408409d8e0894cb197453242218e260da41b2836d044252fc2d0953709ee570436f8e70987b118461e4e7186f23b4c1a08f78987b1c54832842f092102c6a3a94bf0b42088436f836d06ca0da4389870f187a0de476981611242425caa280b10be20cbc37d8340987b13dcae094bf0b2a042432f8e712a5e30f42a78c16aa5f15242a28c189ce30da432f94bf0b1216547385475aa5e52fc2cf8595021213dca3a55418e2a471c919953d83621262a9bc4f70b9a57047698920aa5f52fc2ca865f06d2162429f8e718cba311c5328e7117d554a631c86fca8eb0db41b2845d08c2576c00a83f5232e51d44755401a8022d62a91cc4d13a24fec62254fb85a6132494654f986820ca2a5fc65f297d53465a7899503822c6aa66c7130a720ccaa5fc4f70afe1184a5dc65d18a552c663281c113b5524e2ae8c14a8fb55e48f654679dca1be477953e793662f049fd8bdaa797402c9ca52f7a8ce15fa110c1090cbe0db41b283690441451e24e8728a06f0de429e45b18b124f9a110c65d18a6303c27b8c6b13de2f5c5ac8b8f022a57049e581470f62480cacb410989ee0db41b285b102122364230961882130da48a3836525e61c4c1b685b1016611744a390370dbe13dcab992f728fa3e9c71b9437004e54c47d4832f021208849d8547d86ca0db427b947d2c31522629c832ea8fb11842d852f786ca0db42d880b308ba251c20552f386d20d028a3c36906720d942d8836d0e2a118405984f72c32)))) (q (q (ReplayFast.packedGroup 6 0x23c41b289af06d2056c1c683391e5126be1b2836d02163f24161428f84fe056c1b2836d01620a3c5b3490b8d0a0e6a147cb8313462bfc42c810b1f920a3a301c2ef0f661f1417f8349021605247e4860291e3056c1b4921a917b1674b374615826e35f2301cc5f022a2d3224ec65f29750c1e1129259056a0a4a0adc15b04fe00e429f80b106da1c3c24e8615117a17042c4830713b6152c4f9430783760c1c2a58c7b0c062d72183cb45060e317a45ec36d0441185695f8fc902360bd407b810b0e0a18545ae8999169a1b042a981bb165e393405988138cbe2ce230acfc90216487c36384ef0e0a1b7c30a89f30aa6273405989d10cbe45da30ac7b30fb61eec42a87b90eea06ec8dc839d18f635a41b786e5299a185463c449d807214fc1b68713093a4afc7e488130036046a24ec36501620db438780390a7e17042ce81650b12056c13f849d168a287c4cc8b4d2cc60b4c0dd91b927aa0e8224ec11f2b7a182c382849d117a25ec48589ee917b38cc0dd82d30c0629fa24ecc5f13b6052424e4729887a26ba0adc0b106ca1c4c1b680390a7e056c99595bd0e52204c3058b0f147e2f044858bd690bb1b141d087db106619745854813ab7a1b7c27792bf1f92434ca08853d116a10a42cd953123011ca61b2890e82b70d94487815a8e4f187c9a746cd8d764d9a2b9c65d0cbe2eca16ec6371bb9056e97986df06da1c4c16e84ef257e3f2445a811b2a6203dc0ad8f7885bb00e413f836506da0b7461e811f096f06ec77242dd9352152c4d8427f86d20d9413f86cd0e4e1ca4387871306da02c401c853f096e3f2408582dd174a305417f87b12346270460181490b8216242b98699236d1ca617382e905d6204a16ec7270d9a09fc1b283690e520b7417382e91027249c5af42dd86d21c4c1b2836d016200e429f827f096e099439491691f92042c366932b232a2e7c312866305ba2e52394c36906da00e429f827f0e2612dc3948c148fff549408d472984fe3f24085836906ca02c436682eb2656465439480b30ffe189c3318a428fff197c5f547298e52189c3188be08e53290452547278b9a09fc01c853f21a61c3c8ae85c48d9b0da459044b7a1a63f2495f84ef0dae12dcade443d8cba241213fc0390a7e10f413f460382920454a3e44a58cee1e6a21ec03901620db41b283690b1216740b28c03023e4cac387843d17322c544da814905d6043c24e8bf70aa60bfc8ca8bdd0f621ee4a7891a30eea2f9c2ba847302f51276087853f0e1e56f45b081410b8a148c6bf443d938213a4b318ba516420524a4d921e877f0524274881306910c1e0a48b6081eb02fca9880f48587402c587428f95fe0a2e4d1811517010666027918c81eb1b7c8f28fa880730db4387843d00724afc7e490d3023603dc07c80f51ec217140318db7026a3f0207ac03906da10f436680b104ca03d20c8c5f1114503d67e492bf023603ec07b801b21a613bc38785c10b8a16748ab80632746476423494df053e03d47b6903b1b923a1c02a81990c061ffa07ac16f23ce398201cc8bd0a6e0d94058836d117a16740b2811f0d9a10f41b4870f00720e341c882b7060a0a7c16285c5111a569407a8c3d060e052442e40f59dde3b6c7648f251eb23d14038819101ea036c2528728807322f42ce859b0d9a10f438780390b890a16236849c80730d94058836d02ca047c38a888d00ee5694142828f05164e8c07280c900720b0c32a403991e200e4183cfc1025e3d8201cc07102da03cc7b6902920763fd48079033200201541df8039060e08b439348f19dde3b6c79b8f051e363c9478a822d11e130f608781111609180e38984a52096180c8ae449d893a21925d8c40d00bd2d860bb87710eda467c8d18ea48d9b0db43668998896f504425b46cd887a02c41b683650e261c3c36648bd8e1e10f42e046cd93c626cc17585c10b3616c44ed84ef0a2a4afc7e4810b02360bfc07d87bb10aa1b3435f885b1dc227cc37492dd0d9e27c420189cd0c4a27ba42dc5f120c91b3636686d7235627ca42bc4ef22be14522d8d6630b5d12de29e88b50852046c25b80fb230110f621e85550aba02c41b285b110ae216c08a939517b6561463d485b821e2f0462f8859a43e06ec9524857968a2c3cac28b4c8b630db44cc855d06da155405883650b62276a3fec62b1a4516c62d889e1135635a442c92da8b6316c49e589b08b6316bca1282aa8b5f3f644a5443d8aaa15741b68369087a26d44df9425131510f62aa8b2129264fe45fc427f8e1e1702092c11528c247b2058c1250e1e05e41b680b104430814088810f168908169738998816309fc09282210a7e0814387836502f240d4058870f02f2430c5878b450e0a3d7a1bcd21f0376566213fc36d040a1c3c1b2812502f202c413f42abac5e04440878b4284431c3c817812482f31554817412586d20d941b680b1040a049436f817906f21b341108b5305562f4a110c36906da08844e085af164108861b4836506da13dc0588205024a1b7c0bc8379087a14242d78221136516be09286df06d20d941b680b1040a1b340bc837905562d9c174958e85571c1417582ab1c811426aab8b0e887b1b041c68509133210f459045098b5e2e942848b6e8b5f1b041c6843d1366268c284c70529b510f69fa833b1a710de64f98c8516ba30545ed8b930382) (ReplayFast.packedGroup 6 0x71c8d8910913b21f8408588211f4e535429f93b5139506de387836906ca0db401c815b08e61c4c12687030db652f419b81b70df911ce4d6899313ce0cdc941879d0a7e27541cdc1130b5d06de305839b12d20bac0db439b8e060db41b28729073610f44cf41b792da21b443589770cba06dc8ca94c312e10e6e1b8836d08e6272416984c90e6a0e6c12387df2c461cbc34844738e0610f2126c9a5131626fc4dc82eb049a266c4c594a5136a0cdc3ce424d93163afc4da88d928b63b840f9c04d0ffe102442d41778da246da0adc1f3104a05dc175815b007202c438a921f0f62468c9018473049a13948db86990d9e35a40a48e210aee091c2278cf71905139631581f2849b487c3dd8855049911ce01c836d13d220940ad8177243e1eec42a81f3049b1534a3941f3904a05dc175870502b602c41b681f308e6487c3dc8821049a13942ba89cd0fe653542ab80b307d613bc8ca85a90f7a046c0108551038e568452a47bd911e198c44145a9933a198c4cf4575a43e1ee43ba82eb0e0a22cc8ca865d18ed1396412815b02ee11cc90f87b90eea07cc0588575116613922bac15b104a07cc1b693ef02ee0bac38291950cba275a126d21f0f762154126913689cb4fbc62f447383e620940bb82eb0e0a056c1b4919527de1394239827e89cb19745f04473904a056c0bb921f0f762154058836906da0bac38291950e261fcc1f594d5016611cc272857513761ef45fe45758cc64f845f685cd0ffd11ce90f87b90eea1ec48d182eb0e0a46541b683690da24b7432e89bb17fa2fac0a491b902f616a4239857489cb2db43318b6a88ef131c34941f38072320432e882502ee056c9d0417782ee13bc4128365007213940588bc30e0607cc5d4862b08ee2f32478c6c125f511de36093890cba14fc97541f389de155c0598573179a187c9754177904a0d9401c84e501622f0c381815b177605dc32e8bcc82ef1b0441987211096467c401940b1799050e1e0954481b306f40a2814302ee05f42da80d9005e337423b81f289cb0da41b280b109ca2e6c2a88b9f0e06535a272c36506da26cc412815b0382154427283a1248a1f6c452c69b22a5139686186850382430c374885310421392412c365161e00e45a987330162056c3de8b4c8f7f1a1494647bd837a154438286c1237239343b88777109a209437486830b691cce1b689988d9b155c08f460380c657421dfc167020e008c366415b8c060efc0ad8b448c070efc1b695528693229459e415b877e056c57f836506da02c401c810b29aa13bc28d871506920f9430186cd8dbe50640b29397018a069ca66840a8c0713bc71b851b07ca535494f953107aa1b3449343d5aa62009c2ea892686930da41b2836d016200e40858349077e13bc28d8fa70a7e535438287330c060fcc00a804902ce0f5459c87050d82175c5a494d1169e505c26193991cc611cc7df91571f790f56370836d06d226341a083d48e672c4458985d71635180e08584ef0782146a2ebc6250cc6240a1dfc5d7069200e41b68369077e1404adb811528ae25ac31381f527190efe2eb836d06d2180c1df810f13750efe0858fa70a7e0efc1a4460386d2175c5fa865d2c1e29122ebc10f021600e41b685d70a7e3e9c4f4854313b5175e01c836d13d20db42eb86e9288a27ba2ebc3490e0a1b04425885310aa20cc41087e326260db401c83692b910a1606982848a1314fc7d3948489cb1a1c2da44758992338a1dfc70529ad0d26085803906da0d941b4820506920efc7d3855708ea139408789ac89cb0d941b68369040a0d2408583bf1f4e155c23a85090c561392284c10f134d139637488531042071c08785b50992269a23ac36506da00e4584898916060704264862b09c90efe0588365077e2c1c38183490d824e2458543bf86ca0db41a480b100721b841df811513561c0c23a941c877f0d941b68369040a0d241b2836d135200e45dd81c1146e18b491a92d086930d941b6810b0a7e3e9c01c834920162c121a4c543135a0454584415b869214041b2836d02b60b0a1a4c36506da056c4d9836906ca0db40ad8205060a042c01c810f16122c140e08fa70a7e1424928428f8fc655f2102c9a5021e2c020adc6d10d8200e41b683690e0a056c10295b72712513c147811516350a3e1b683692349081601c836906da056c382810b0d820a3c9c4820513750a3e1b486c10a7e3e9c147884b123e2912147c83304ff19745fa42058da20bbc605958f1641056e177837102b64944097873282b704f409987bc807302c41b6803904fe23c4147815b0692042c7e485d7040a042c7e483bf06e20bbc30181150f7e1f6c425922114ed0efe1b8853f0e1e26645a68b452aca0efa485c4b508cd175e0858fc905550d26147827f02b60dc417788f101620db42eb8b5d05fe1ec49018f9f0691175e147827f02b602c41b2803926560db4360824d0bae0dc44cc8b4d02920d243e687c50e121f6c48545d78da20dc4372884b0f8a0d244cc8149169909361b882ef049a0bfc3d987db026e0e720adc28f01620d9499588f1135e2f6c368815b161e0ba48db91950bae18ac5d745d7816615ca0adc27f051e0d941b688f106d2056c4d78bdb016240d42eb811f13a11aa62cd85c08baf1b449958509275e2f2c4d982e909d24b348db889d0f621aa42eb967893a3)) (q (ReplayFast.packedGroup 6 0x71c1268ebf0a8a044c1758eef0abe269a126c9c3106a182c21e89d683e7081413f80b106da1c3c08481bf032209344e989df12e6047c0f981c702260e6c4e241f393a6047c0e3811303e5093613f870f06ca0db408481bf032202c41df8bb90842157c12644218e0a1082126cc1f049a29b2210c70f0dae1bec3058c5d087a29b21dfc27f040a02c41b683650212064408a81c10e1e06fc08f839b185629fc12681f3178d0e6e2af85451ddd09fe058803906da1c3c1b28109037e08140c8827f178629e44ee8c5b2afe1ecc3ed81bb25a109fe38781bf04fe2f3c4d68bbb022a28e41bc8bcc83e707cc2a48eee86f317247c0427f8e061b5c387827f13aa044c1cd860b13ca10f44ba427f8292043c1bc4205832204240ad803906da0d941b4870f040a2e744dc8c09180e06fc5f9811504fe30121cdc6fb0a7e16ba13fc5c904fe2922102c0b106d20db40c8810902b60d943878205180226dc5ff8b9b037e2fc408a8bfd148e172413fc1f50c2619747d9420586d2056c102827f17ee13bc0848c1104ca45a4387836d07361c0c0c886c7181a1974306963707a61fcc28a8be30a7e1324ad4427f8e1e0da41b2836d02b60424102839b0e06064436381bf1732043c0de827f1c990e6e4df81bf136908162a2826506d20d941b68191073608144a5880910021d8c40e94a50e061b1c75c8809100e1ddc3dd88610226487c18180d913490d2695b894a8323042401c80b106da0d941b4870f032206fc1a48b15162e262c58c8b01037a0efa1a4c70f06ca0db40848191037e00e4058836906921cca0dfc1bf1dc10d261a48a19142e283c50a9051077f15148d441b7836e528c59e434987be0d241df43df8e061c1458343bf85a62c2458281c110b90d2616981bb07421f6c3b7839d069106fe46c945b037e22d42149544869306ec1a48b49125a22ca1cec6c30cba3eea1a4cb47069246e20f9c61d28cd06fe36b84ef0ab206fa0dbc54f0a8a2c920c8c15b16b904260ad810916ba0da40ad8109182a0d94084815b17b6056c058810918f606dc1b4836d016200e40ad8109032207cc147d579116507ce0f98c72836713a44a5924b1baa142c2a0858b08de177401d83de8323043c0db4145a43e1ee43ba81bd237104260a281b70322042401c836d06d206cc0f9d21f0f721dd4ae491b8836706dc0878108832304240db814500720db41b283690e1e09940c881b3021e0e74381828f0c1607ca147c7031dc2047c5dd9391129606ec404828f1de50e763638703297a07041ce8ee1023e3bcc1df8ba711364e441478808877f11d426487be873b52f430581c10d8e0efc23a839d0cba28ea1dfca35087a2eaa0dfd4110a7906ce5ce8703297a2e5426488f511ee1b1c5cf86210cba10f4430920d255e41c441081b3037e0a9cae287a8832304240a287030db60d941b4870f0a7e1bec3058191173e10f451941918e1e1b6c29f86fb0c1604240a2870300720d940c881f3947210f45e641918e1e1b6c29f86fb0c1604240db8145297a0db41b281c10e0628fc29f86c705a64b445cb87e10cba20845d58541099217345de85b3114650442c495b8821306dc0a287030db600e41b283690e1e04245848b01032214fc37d860b141e2c2c16986c30cba2e5a0c8cb01038252f4581839d141d04260a281b702921c3ca5e86db007202c41b6836506d21c4c0848b29162207042728af7077e064429f85450df62c9446c81f328b506460a48fc1235215645924109828a06dc01c80b106da0d941b4810916360da41b2836d016200e40db814502122d3c1b4836506da02c401c81b70e1e52f40a281090b62153c5a7410982921c0c387862b03222d4c361865d0211064636d853f0df6182c3618b190a8219742648b151f761c24390907128b606443f487cd10560f4c17385e708421eac1a5462b96421c3c31588d928b63b840c8804d231d18ae36187030c562cf427483db25c11a4632e87208c571c3ca5e85b1a9f6052450c81c109ca28341df8fc12352156450a44e586e21f0c4734145836e00e4058836506d21c3c0a28b9b162e2fec52394bd17be09360de810f243e1d7c2ba41458e1e52f40db803901620d94126810f028a2f0c6138a79243e01743db879118e218a40fa84e4828b06ec087814514fe07d496f83028aeb153ca2841458aea051453f45758e1e52f461441458a9e01740a28e45178909365a381c1142e1c3ca5e8b270a9e0e720dbc0b106da278c0ad803906da0d941b487130e1e09340db89ad1326279ca5e89c712ea01744f281f50c52211c3db879109cb0b4c12241b78e1e0da41b2836d0072056c389824d09ca1c0c0db94bd136227b432e9633113106de387836906ca0db401c815b0e2609340db8575139516a6aa890808aeb0db40e3854f073a25e20dbc36d0e1e0da41b2803902b61c4c12681b709ca1c0c2ba85a9138611ce2a784728b531c3c1b6871309de236477085a9021622d42049341230111ce4b88473138516a6387836d0e2613bc46c945b1dc222d402685f110f654fa2bac5450b6226ca272c997297a26344b2854f08e7071c1cec2d309924c7a0dbc70f0e260da41b2836d0072056c1268473036e265c4c48987297a0dc40e3898d073a153c3f08821276906de387836906ca0db401c815b08e61c4c12681b7136226841758371294a) (q (ReplayFast.packedGroup 6 0x1fc2ef83570eba011471b40a78c0e0fb447540818e0630ac3988ed1183a158c61884db098e1e9c04092b3149220f2040cc1d0e0630ac39884f1069a3b442e589cd15a2020465b80a7116e011428d483d986a0c8c61d870318561cc42788ed10e0e4acca218b2f0a7e4bba3d3c56309b6307461884c7186a1c0c615873109e215fca218559064618fc6ae45638e0630ac2ca85628bbf0c8c3818c2b0e6213c4383869d0f4e14fc812851502160f4c0bd89af0bbd1e9e61d94e924dd158e3818c2b0e6213c476887070afe4dd4a2189cd0a7e158c6d78c3a8e631c0c61584f7184a1e9c61a89df107a3b441a687031856118443e85cb15a2273439886a10e0e1a741ab85cd18721834597811503f24b541804357ab821b242308fcd1b7e097c1ab84bb0daa19e243ec3672b3653ca398cc250e0630ac768869f0d2a30eca4283230e6228e4597483d8e0620f461547a78e0630ac2ca87031856248c7688c350f4e11843348f8d0b061ae427e815d1f9a097ca6f91df232d1e9e612870318563b4434e8c1d07ba21f438c8a3d110a0d8c1b289cd17ca2b4459782d1010207e43d3487d983a1a5434e8c3b0646450471c434d8e0630ac7688a4714aa13c41a68773949e0d54ae0434d8e0630ac52a84f1069a30c443e89231da2307426385592886409428a92b30b0a042c02683d3139a051c0af875d0ee6290252dc4bb25392956523834d0e0630ac76889df08c2293c1aa923c949f19a423085db0caa17343954a4790fa1c0c6158ed1146a291c79a8a498ab2510a523c34d1da21c0c6158a3513bd29063a48ad0946b3e34b0586b91469277e61a8c251862307426d83ef13bd0d363818c2b0b2a21f438c834d0ac617021a6c703185621f47688a3d069a473a51ecc251da21c0c6158719110a273436493a5230e19ac60e8c3507de2b441ee808119624d742e1487d987621f451e8551186128f651e87030b2a30aa51ec87d0a7e1c0c6158ed1147a4f946129375266a409251ec87d0a9630ea51cc10b022a459c4e6487d98761c1c597887d0e0630ac76887072186042c8b3487d90fa27324efc4c713bd28d623085db2bd2160a50ccc2329c230ca504c7332b62009a442c88527fe191c3fc460187e657040af860093d31d7435f49e385f2046a4efc3dd1a9d2776335871693b31c0c8a44315862a0aea4eac3e50a29274e335858b04b61d2432a86bb2a4e040a4e8c69f24b527261168c98938f370470385ab1c05271633586529387152c088819093731c0c67d49b79e1236241178ef8936b4e6c9b149af90561dc24d6c2111dbd26ae6dd8d9f028204dc6cc822d1b3526a68f087370995269e2b58466934b20a43d99629129905de174817693430ba4af9499d86da0274336829c931319743068988873f4c741cf499b8cc63a2a4c6c66319f526262e48fb685db0dc4176496d8a2654522f6c5c90bd925ae11c8de49297172430685de923f09841af4903809a525247ac25b1f460d7435d82f1035e0c7c762489b8d864e0a1abc6bf06ae57aa447c6510cae0afcaf54883a0c61be48344877a6be0bfc35086a7270121b636595130a221f62435c46d107121760c687150931216ea1d8a9c82e305c473b485996562cfc1eb8b3282e305c40b9816d1cc92096756817320412026b048abc8e4f1c9c9a6934f0c46296a3ffc4b123091f0e1338e888f7f00e414e47bd80de01d473747b18c5a3dc23d5c36506b11d8e534862318a11d862b0851c8ebf44d428d4735a0aa54e2399c4ff09fa009a394c66d102d1ade50482d1149d199e07e93568c571294802461d8e9212d476245b3808e081a154c70517b5092e0e982a9049516c633585d504b2194a2d7c05f211600b4004458b86ca096c88145758d8e045498641ab886e5a442fe8025035602e4112447d80f611f2272c0b7018a138a23ac36306b111ceaa2916c88df00fcb0d4421a83e287c1dfc1f103ea2a8a1cdc4f70a790a3e52c863521f509fe6378545190909361c694772165081606084630b0616141dc86b90cb107ce07584e2837f4d7c17f41b3a45609120c8c3dd27d638e20adc6b70d7618220a4c49526621242084c10918a2199c57641098cca198c56c40d983ea188c7fc40b18c46241201cc15b06da03644f9803902b602c406c820503220d940848bd1021e2164639410982b602c406c820503220d940e08109029206fc96f8a7c82930d940d9814902b603645ed41b38322042408a8501040a07040ad836d01620364363836523da1dc43b68777233e200c8d181bf0e061c249f381b31f1506feabf8bc8821308140e0815b06da02c406c819102120d941b48713037e07cc5e48a3d0e060d040878ee5049a0bfc8ca87b90ec215d45d680b317aa198c5da424d947a13bc17382e916ca1b7c7bc81292b9e046c6e0804d00ba1fcc5d641f381b208140ad80b1032207cc53e82d31c6507ce0c8828f040906fe0ad8c6f01b308140c8810906da0d941b4870f04ca06fc13f81f3049a0704381810f051e047c7728337060a0e6c1348eb90a8a202440087630eee1eec40e80d920710e6e51b92df207207d45de428f821e0a3a126c1f304fe0db43878365021206fc1028191023e0e6c126840d08e60644102836506da1c3c08481bf04fe07cc1cd811f049a15040e3805d1d72044ca06439b92d221dc4b8424d8e06) (ReplayFast.packedGroup 6 0x1d74320807b1c811016202900498d343ec81081371f39312e2ca8a0887c30f84334845f09a61242616c0c7277921166ce8d888a07211481f92751036140a605c5d31b7a3b4a1b8cbd318160dc45c4464b817202ec33c46418eba192c32080bf1de130866108c2d1f592e0e3818b8287f70f241fd90049887310c6258c689e37187c34c42638cd23f34131865098970f5c1ed8c5098870f641ed8c429807312c6014c09837a06ec6044f118cbe19746284f098d864f4a729c40b1ca641ec0638ba89b6f36dc6e04bc98e061c145e44ef982824082778c5d31c8245fc33c4ed388be3f32259c4b30ca91e0623187809da31c145eb4ad58cc2197c32e8ad49d9751ec3724ec98cd60a7275fd0d9215a08b48434eb98cd2393274fc63f0e4e3a7a5a4c555162a0f045a44e77916239da759c669253e1d72752d27303e53a7e2b4948521f5398e731853c81e717142e080eb095a137a003c0f3000d05c60b88d6a9d1708bc8554e878782460a711c56d1c451de63bc8c329d03411c09d81351d9539de2e684f9a16a13e40134e6f9a7a4012735c5cd114539966c1822d1b09398e06291da9cc341ec2484e5180460fd2727c4c9098a298a601cc1b098e30ba0b8c171045e300a4efd5e109be12bc3d780c113bd3936298865284c70afc1314e459c82458c29885d322fd3906329865500fa1d7271ac211180538868248e2f026a3ec2706d23123fe0eda4b5c96b25963764119906892d7424c4b590589beb01341fa4db79b6e406a6f2c4ab03e502ae07580aa9b3f367c6f2841b082237fa6f2ce09082643ba6ddcc85037a27ca249c07700fa124a6dbc413202d36beaa3832e9b3f43e4701841721d11e3e3c7824483370eec1da90d5056e066a6cdd5bd1b3310a4a2d41918c1a17240c84d89a8462df26bec6e51096213441482ca9ae301ec03b829a960b0ba45824d6986e246ba6aed4651f2e3bc20b6c37111ce05b47884d4f83ea501269cc1c31d8133de4968ee499c7471c48d818c99bb08cc8044cb7a5da41842c749fb93f6475c0f88a989177044c45d4cb189922b4a602c4c9188d264e0dd8992937726ec0dd93c11809093e15a824e8d33150c34c4ca186d2542a42bc55d20791dae2aa885681531a543b540018152000261ec40d187930ce06e8c3299071c742e24bd18a222f424a5c65d12950d361b2834c8f7b01c43de4c7989e6536262fc6c71f7530de61b865287670cd41d942cb8d860b2a1a7c34f24f5317603b965898b713dc8be476b8e0e38d22b8c6d10ed502b61638fc2800302b4000419d832e15c2003c19d000d029e46780a6987b106cb204c398cd6595a619c1972c0d22663828898986340aca3f49bb9376071c4f24993838e264a1e3c3c7185701341fb4c29964a33ea613c0930319308eab380f92bd92bee386870f05290b9614482e495f32bec2a18af882f31c740bc476182161d8260fc1bd0b6930761748bfa9823069c18f4b8b8da21b3c5c54c0782ba301c2c186bd1d3d301e0ae8584884f109c29e4c039cd657fc6b88fb49803152c6354bff9712150c5c041bf85d204541ee81be97fb0db40aa818697872f0c14a4bfb822a4ae25fbcfc9116a2d225fac66d2ad51fc619e87f094931b2c5244bf389de15fc2c28b9f0b423b4a5f8c6d105d2044c2a592dc97cb4a3c5c74bcda4b22f325f0c047009606325efc71d22952f7638685c497a303f4a8a4bcf81ee0cca5e6c225056a0a523a3c2b50e8d2f2e1d191ee871f0e3c08d47fba4b21fea5e3c70517810e3e36f838e978b069c8cc4bc3a7ee0a625dcc2b506392ece1f1951c975f447c14a4bad8cc620ca005d56d00152eae27b917a9753079432a4ba7ac6229ba5d2d5152b9a113228cc4ef0aae14625cfc6cb09e21afa5cbc3eb172e11325ced611004d2e6e36591352a7d2e5e01f8518972b011414e4389870e0e240644b6d80720a6a25bc10f096d2da67cc81351c0516ce14a85b305312d862488e5109292d7e296832896934afc5a44b4fa57e15545a4c3f321a52c9630f8b24968f13442e24b2b8e0a20ba593c3e10921093e36e82b70572093a2cbc65f2c1911462cb84630afd0a9615284508d071a0c342931e870b0e140644b258c5a2a322e7c3652b1913e627c85ce96330cf487d4b1789d2533c90f4b158aaa434a588c4650ca1218e431840720f52c2e1b6809d03110c8e1918c3a961330d4597865d2c1e2972583c71d01092c1608a91b68647020461a8b71064619746ce4b039dce37d49854323864630d2580c6750cee032255ecabd16d22af47278b9495ef19d4258879a957b2ebc1b88b70953b1b0c9564a7da25e4dba536c6cb22952956085851c9017202c2bb4a4f87a6042ca374a4989de173a523c5c726c529063409100947b0544ac34a399b324bfc7fa81391ec5277e3ae865881ab3ab401580cd01a91cc61b68730939b4a6414a49af8386061a4cdc1a7030d248e0f490cc91eb06ec1d048b78eba3b12396c1bb021e1cb2442c623087921f633693ba8d330f744cd86970d321f04997483da7be3d52300c54b0c011e9e1b595b48e6319b404e829a8c0f04048e84601a7be4e1a2efc65d19f5172e89091170ada3f7a2b1c36511e90d5e1f283ed0c010d3612d94490e9102063818c2b0e6213c41a689231da230d404084611f1a5704959814702be172c4e68ad1014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ce49583dd14ed22ce5928a330cc62c3c52287050d8224ac3848d2313320f4c3bb853f21522c5428e8b4d16a6042c4594a4f9256348c52788f0948b198c89c4a33823a28cc331960f164128ce522811d14661c1459286631256348c1e9853f142229544784a45823a198c592892b07ba2912495c6c11afa1a5c34a92ac837f198c0df45d78a9a198c2eb83d9125531369bd85511df930e62a594f697ef15545fb48f191e21a5435091b6963b070c79641e78baa079a51ac6cb230d27562e98ed289e713cc4ea4a098e0a226a4e1d0c314111dce3b98a3481b3197406c4205817608121a7c079069d23a60718c5c90ff509c812484597720cca3a8d3010c6e1d448e295fa8ea318dc86a447f908a348a23bc1f51dad06d617482eb1441047659281b508fe1974484847f036a1d441df8b1d1032270c1b4865d0d820474382960f150e4aa49bb87f70e5e11da08ec47f036a1d441df8b1d1032270c36583690cba19ac5e98a3f098e07d443f810b023a0b1c1d6936120e641e429f84db0876147208ec66b2c3a047414a829d04b201fc04b88e907a61d7a4e1cc39138629ac5db81f51131270e4e18a770d322a1a61cc66314d631345db8c4503ea543258ec75108fe06d432e8b1d2c1e2a1c2a89028963b11fc32e81b5077e591c16e88e09387198cb07475188fe06d41df91210ea253fc32e8b1d12121c14b078a7707ba535c64a903c9213583c5354751877e448423f81b50ea2591c24e88e1ac1e28c44bd8b0514ed11fe0da83bf08fe320424e88e117ae1c142a88d2291c3206416e89ef27f631aa23fc1b5077e127423f8bd70e0a0bac6919195192a53fa23fc1b5077e1d4416e890888ef19acb0e811d08ee444426382c70cde0a742d8807f012e3d1c23f9135089e0f4c328851b022e1d7240cc66b128a38fc9908077012e28f4747861d0d761d740aa8fa288a33b9c2288f5e8ea33b9ca7f86b10d5a44ba16ec25b1872402c7b6801500323f1416a86bb1f6a3e8a16ac7490c3a119a164c663285506d61df83690dc22d6450f88e316722384313866313862d4c2a886e910a2214c397882108ee228413c9111058e0b2416a81b52b8a1d4440c866b2b860a5414e85e923ba0b72536c3dd1689270e38e89c316b22ce43318a1f0c4e0efc3358a6d22732d141ee854b254144be3359321128a38fc30e8c5d1479270e5ac8b39143e189c4cc89c316a615440de86e910a6208445049c396b2287c31383bf13322ce45ac89c3168a448636594fe947b096c1a68dcf0b9e12d451e42dda4b20b72825c66b04b63b14a938b011c993bf677e8b3ca05f19ac82543bfa05e0efc56a8b252c2e583c5054f6381523d8c67d43bfa05e2c9450f83bf01522b5436091790152178434b92c2a22f04549825109966a0f745a0502f95aa2d645468aef03da445c56a8aef16b22a348908b25205e158464184bd059e3e44349869b221220ea817cc5315de2b54592902f186944865ac8c01964a24266358c011211445e640855126f144263d9946ca05f154c8175101a5a64ba2877c6e52c2e348286fca0b151a585c50f50d5a602414a866cd451a4540fe81f8b58a18b343c68c822f1949430e03c807d0b0527e616989f8a12704a47bc5001a0022f32830c70315c93fd606391c0843f087c19944d19dce13447fa50598d72437a82ac1190319242608989088a3f170c28f85c49b7b101c013438f89de3e9cb0888b5071d087610e8e4c887f10fc6de4bfdaa3a009c2898bfca0972eac990836d0f02316cac382550529066e19e819aa08f1c7cb0e503f822a242648493930dc52c163688b04a07b23c49af945ea0770454a679592a073197c23b503781ce0a72818c7031a452ca62629479165140be262949ca05741d47028239218d40a6691900f8e0a28fa145c28b11e1402e61c80491c7d05262578148a003496410e89cc9623024404b8b0116213fd62ad8c82984b154c2a58c249fe31c7438b4f0d8a8e4ca277ec54b1079270e4e1854b0d2e20f26c6cf0d1b1a08bc77e4c37846e424a563c259186d1ade56386b69fbf2a142a28a7495cf198479a8ae70cba150c56e47afa3ea1eba7e1c7ef1f853f6e05a80bf05c6161a26cc03f09b13f6626c891a9f871c548ee953c9f83110c24c4fbfa3ba464c14c424ba27247f41254ac785a62b1a7dbc45b01913ed6a93816285cb011c1724c478cbe311a563c2cf158d3ece828902094cb197c5324fb18cc21974502484385a6210a7d6c6b90ca13ea6939968e9eff3fdc7bf81351bb53e7e7bf81391bb5136626c806093f30b444fc4ab38e061c1455944ed89a613b2573c65d15cd3b1ea63872098870b1c9f14c05898a301250ccc431431337e3618cde88e311c48184da79d8e369a7cbc12d1d013e2e72485c49ee3194c32a85d308cd3db661c80451c7d2c46720807b0eba2c440134f638d2e3c2255ac4bb2009239e32e8ab4861f239c1878346956b198455a4ae78cc22b9a604c3d31fe10c3e1238147061d26fe60489bf038e279a63dc70318f526fe60489be9ec30f749ce8e389ebf1664064439386b20e4c7acc359034e0d7a7aad07b24d219427a2cb010ca13cde04d80269e6b198432e8aec9e5301142d34e819d024d4226cc4d90b8936f621d85c48c831754320492b8d2a24aa3d7c7150932125c27280e90f5d36269e684968c83) (ReplayFast.packedGroup 6 0x63452795ed0a2606a40e1853c88b3302c33480b31ca5097622882bd02da0dac0598a551dce4c5408b875d04ba465c187425d89ca09740bf845884bb0dac0c4919d04b90ffe3a78064861f0c3c36885de87f70ffc1fd4a5582325322527c66906d6470c0c4919d26223d122efd32b0bbd291e365811702321d7475c826106a244d44f44a3d81f254524d1d1f7135d0a2e37486e50da20a2a3a8ca450fb1174651e858a888b23344ce81d724750af60b684510ba21b8415e916f021611145ff8177134511168b7809d2bda03e4a8a81c32b9a0cf474f92ed2a3e11147be901c8e9f03a48dd45d18ba2080c228866902da1b843a786ad0b9a277c5e5837f0ea2437a3a7c4510cd21d3c456c8b111591dce99c920504c2009a3a7c5d10dc20af4228866902da0dac19e89b31d3e1dcc3a786370fe2024c8ce808f031a055409047f196021fc23a7c20320f243ec3a7885a8ee749941c083b08e9f40841b586e30ee643fc2d590f909aa111c1bf874f2a3d277e1b586bb216217542e9845726fe277c026818c93bf17542e986bb0cd211d422b864f092d270623094f293671b8456d96171347152c2a88b3c8fe319a4902865104be3eda3b9c6690b464854b2946e388c236fcb058159180e296a2e8c2bd0dc217444d98adb21de2cac42545d18d861ba442585d12c2e19747dd8ab88ba31ba44258b0f16562a8a12ec669003e3f34131865104ba485a22cc8eb23850e562d5885a857b05b422886e1072a0274336871d233657b461191511dce3d7c2e881a9057a470c22c8b068ba33e34aa687f0872b11441ca853f1906134c5848547168a585c5704395872a1ba442587e7101a20040b6871d08a20dac3708669229a066c37185890ba21fc2371c71d06d6461cac484d30c7e13b619e8d42872b348437188510e5e212c40688010cba05b438e845106d61b8433484ed229a16240cd83950fe1066e38e836b033517463b98ae1245e2b921cac773168a48bc5a642bd835e0e5415e82c5240913b60b6871d08a219a48cd836b2b12250c25e84d3099e3e4434582c70cde2c1c9028651261212140c4445188a235f408e4451938214fc08e81e90cba3484372884b1052179c1e990d3023a07a432e8d210dca212c41485e72286171c90c89c10a7e0efc0b69109134619ac522922306d6320ca7f8be10d5e081c0eb85d129fa195c4ef845109d92916012932c942753f474749c1823a07a493749b38aa2152c5dd49a395f21b4462648e189de1fcc2ab961107c620be818937e8e9f070c09682f92b290d5e1489560861f3ed457f428b97122ffc2a680b316e1029e27888cf0d960d8c33480b31f1a57047f8835702be459407280a682db187c4708a1302da0a2c18796171dae07a43488a5516091a461b2825b128a38fc4ea8077013651dc6188c2d11d10c3e36886e5109a1b0c590865d061e2a8c7b6960d16990c3e37288510e5e212c414866927da20bc899866f08c212f46df869109210a2e0b68a1315fe585c558865d1eda2e0c527828a858707a4522416d91c2284c559830f0e9e1b440bb86e510961f144d189b302da302416149b38da21b9442587b32b2640a46048b989347238436886e510aa1f8c42587c51dae07a45098669138226cc01c961e8e9f0c3c5598a471076212c9f086e50dd2268c5c886950d3614fc32e889d007235b45c081e91cd63e9c3a781e301f60bea523c39d16cd1a461e98a46861f23845098d210dca212c42687c515ea2c84187932b0d861a4257acd210dca212c1ce8af49567238479486e510961f145599617156205dc564898502da2ae2559c8e11e521b944258a1315fe40f432e8ab2a07b1f14590830f861e2c3a1c9c25b072540c61308c309e531b447da8d20905f1b94417884a86af13c41ab9196905f585c41787031699238630f88e11e52284c818903d1eda1974b078ed3149d40f679488e1142640c4604c65d149e24ac604932aa063284c3618d210dca19744258fbb161e3db49388b4c91c323848184f5f8cda22ac48e86b10d5a3d7a470c65d11c140c6794906114262d1481e8b530cba3db42a1903116994186509866d1156247435886ad1ebe40f2794d0611e52295632e8a549e53418450986c3154643bc330884b106624ac38183d3169a23ac8cb8f291f8941868308aa30cca511c7b15061ac2e2c165588ae1160a261281ecd21161e40a638285de9f6b585c5584ab38d8620cc93383df03f22aca7b6c4610e920d3435c87729ebf096c712861d228a3a3a786c6c3234d19de12d959d0cee0e4a77ec3db1e193b4e3818a7e9427187c50988b31afb07a4b244a1391e2284c45981e910263d8a509c627142523c630f88f09abb146c025910a91e3198c45981e91ec522ce47888b318a5079e17b81e691e322cc6ae865f164a23c408789ee947718b451d4d5d91662d62285c3dd0a1522ce459865d1213242459c4a459c4a46d44a245dd822a0c0c2ee93dc916722cc592811d14662914592866305ba295649583d311e2042c7e2961720c2293a522c66313322c8449583d307b22cbc5228cfb0d9e100c5ad4a458e061a545a686e509e242a47e2884b10a64b5c29f810b0ede20846ae8b5294672c945228b250cc6583c51948b394aa22ca62ec5cd2a7d2956331960f164a24ac47883d3021629547e2932b28de348a52ac663164a)) (q (ReplayFast.packedGroup 6 0x123c075818d2756545410b494384061b2c05d80b702c6392c011846712862e7c5928f9b044232fa7cdcb9f0d962604210827f207e31aa5cfc2030d960aac7af42498b9a1b74178964727fa0eccb218b9f049211842be86bf040622cc7bec2ab023e3d7e65f8cc9884235b2124c4f727fa057436e82f10b9a2e7cb21893304be5984b23837d06c60ecc2bf86bf0e221c2c101811f076e123c945849511660aac65f8cc9199a00246b6846d04913d7693283b685df0bac1778a0c9adb2a2c9138aec977706bc9044ac38cc2527a415c55d1ad903ce0798b06900320043d985dd2bed051608781448f43186416782112c4251aa13ac1f504ea1e848cf882b28da1a944a646b597762b0a10fc6bd0d6a087a561ca4b059e2b0a612cb1518493d1619b86d90681211635986bb108a55a213fc45104fd3cce35f9175020a56b2794c2a3045a4c3a77ec70d09313b1e828862313753aee0e7800f045a58ea75cca2b294a29ea61ccc3903193a7e42d81c713f727ec8eb8b1b03da2b0a730d66d00cd394e38d80849ca326040de885a9c8b2b74a108b3e9b531b2c79d8c5c9b2f1c0c89f4c07826e04e46e549c18cba3b1a254c4a906ce19a423089c12c16301c35786b90b72270a517c1f1145d34e6363930c86770cec69c4d89807207cc14e4c2f89de14541e98fa7016631fc6178a850c52042c32e8b5103ea4c126bec53f1ada1142537c5510a9629ba6b6c59526151fee13e8202843b496410e87fa8c2b36a475d8615267a365a30acebb0c2a36024d5c9ab12d53486063926a9963148c8864be3802a3942596d1dd206e01a24e5ceed1b8e04c47b544b797c6272c25b8b2c989b3ccc78e4c39aa225732611c4c519613026257867897ff3da4920829897cf230ca944bbb85a60b445024bb3a0264114827868120212eb61b6920e97534964aa3835897331b7ca989093004d03d60948ab501ea089255ac6df15692e462579004901320249764b83823e08847ab447b896211ea5b8c70318ed06160c2851a96cf1b143638b3e967b55447224b2b951e18dc8354b058d862eb257cd1a102f92bd608a8a74959b49d43518a9c8a071b0c2814abf9b12136a005c6d90d92002c1944ab9821e260a55ac2f52add052605d845b02922ea21d9c2f106fa0d8c1d94ab3916a31e2558cae9037a260a527c70d0e2a0eea2f7c557149e17ba481c1191206146a52dc45b0921293e08c83eb0a350fee33483fa948f0f6c59849b589e654741f681190a391f061ed8a3c8bcb0bc471244738ba611ca281c5030d3a1a7c3e085e48a0f1a7434f80810a0e18844da4a3d8992540a50bcc5907ba31ba4a7c6691f1a11844a742bd83f21b0c15e49d989a619a4248844f29d627624d1cb01240922ae12c8458902f03a424c477384ae5802394c09720a90fa604d83e90e511d3e1ed83d917cd1b8e1be93708bdf2eccad9456187ea37d4a64444587ea55c2187c10d0cd205b4187836d013a3f6c390856122de06245f080f90eba16a422245618e4219a41f0820704b216c40ec8561119a39acae34561813a1d3a187c30f01661b8a187c10d05be15842f786e1067e0c3c2698b090c7e2b3430f85472942432a1f0c09925f10c3e30f85ef0ac214fc2e2870f0b7e05b433487730bbe0f84201830e901302741b6916f147a0622371c6e30ac11dce5848acd18721894b0b45df81324b1a187c5ef0b3a166c0868fa5115605b43b9830e8ac317bc086866902da1b842ef836d013a1c842b0833f1346205c1f395608ac305b408685df0e4217bc334809d06da558436585610b76291a2efc5ef0bbe155440445df8bbe20224d1c6e10c7e187c87d48098dc2043419f82df0bde19a40b6861f21f618fc26985c50e1e20248ee8fc09013080c83a901d1c0a40ac8eb81352a36268c7cd45df8dc2043419f85ef142e2c2431f861f1f4a1ba4425880105be432c10190790bbe3bf4a508808948f12647f6818c8ee751dc3b981552165285e2ad85ee938719a424a86511f9a024c23e49b382aa0d7a3b9c75d0ee646fc417494f956a19422f7c61f0bdd1ec622f80268bdf0434334816d0dc20cec2f787b1208e3a7a3d8c721013a02cc3a7c36d2ac11c8604e836d0cd21cc44ce916f0312095412c908101f20b8c24a894f093117be08686e10e42197419d85ef0c7e43322f7c0b30bdd1c862f780b30dc7154c58445ef8cba043437089b30dd2212c19d86c30bde20cc2b48d3e8bdf1ba442586c3106634fc2198d448bbf0b7ca268abf0f62285a254c36713821ae43714459aa12270a228c54b2905043630f810c857b1c84a2c8f08851717343f8425d8cd2116c2578490821b0af4086912108a205b415e86cb021a02741b58ee722de2954af68117038609741f383e50a22009c91b875d04b216c446691450e623f3425a9163075e01940ec85ef2a3d09760b682bd08a204348b7811706d62954773837725da12a422f802704b216c4466916308064f420cdc48917bd0436370810d0e3a0af40b686cb08a237340cd410d82da0dac22882bd14aa3b9c05984ef0cd2097408683e528ee20bc73589a306fe3d54359875d148e5572086c66901664c5408b875d0ee60434735840728ed0436730864b0219097622882bd0d9605b41b5828b109620a4059866909de3b9c12e83d326c6171c22c86db1cd6223c7ae8461090e) (q (ReplayFast.packedGroup 6 0x1cd604b82988e67390c59647158d8e1d92058c65d03ea02c43508cb28d6b07d4169865d24ce1e3a221c6b508861c5435b865d1ec51ad621084438d6e1c5416f86b50e661cd431f844304060d0483189fb07421f6c3ee87b3109a1b9434d84371be604fc17f8b5888871cd431f87330d6a1adc10182df0682418c2a581411c8a37cc22187f28e6b1ad438a82df0682432a399c6b50e2a0b7c1a090cb218e10cc31f4715964a1ade16f82030d6e33241a090628dc73ddc6e981351fdd0a5e38a870d149e0a5c1da4645aa8640522fcc48d0fa6410204fc01505f23e8c04f45ed895610bc8c0457b8af63fea2c7d25d0ea115ee2bd8ddf0bda3c2c09e909b086a163c03445ed8af6377c2c791ea8af701642bd45dfa486016a2c7c5df211a039c2c745df8bbe42643408689213e42742fb864a8bbf03a42c7cddf1ff615ee0a08f750a5a426a2bbc6c3216d14ce66a87168a3f0b3c0f88a7c86fb027447584e708c219b46df85b10caa1ae435d86ad0d660954ae0837d239a3b220c5c18b048e4eb21b0c15904b60d8227cc7332a56009a273c15709fe570226ac66b06da0a7490e80971155114e01195d71f8a119a1e8c971021e28521bec58f252a15fa1bac1c10fc61ddc1d08c4327090d862b187f886af1b1443b434f86d2389412d85cf069a27541ae84b522c60d3a13fc3690cd6096c2e7834d096a192c8b18bc284e719b426a85df196d09263358e2504b61aec72641ef821e4b3c0de8af883970d5c10141a5aa860c3cb3c41a391622c02095c57b2b75036e3618b66814f1b3c2f693e0811f005c780400f82562c941b1893304c20bc40478ba92c8e4ff41be83b306860c1431b8203023a19a40078d0f20f241f41d68b2b1fee036c67c87d50efa1b7c71d8333034a068c9cb84f71f1a029c2948d7d1705068e83e8ff7032a343c1cb816b13be072c1b085512111003e0478363126609841788ba906fa351c36f93fd0256591c101811d0cd20ecc0478637049224a41b18469164a24cc13082f1175259841be8343072e0c1437183ad001e428c84a900319f21f3c3a089411d2247746f3813b1ca205fc78b400f964a1b0418281a31a9643448168f29001e3ac48ee8e11027639440bf8f38834703fc5928305055a07bc1ba81a3032a413480885330a5208b44f4961114de41220f7c1cf04062c9418287d10f9e482c3a0930f04363ca46ee81ef0d9e34d480891dd1d42033c043827319f509260958b2506c624cc13082f1011e2ea412f96612c8e0df4182870b1a9234647ae82ad04921f44905930f1e5243147d48d3284932c941be8d4906860e5c1828375032a33f2095c08f2c8e0ecc0958a8f0c6e085e1018cc91a1d04ae1b1893304c20bc40478ba928e2091cb23837d07661b7c71d83330256092413f86690c8a2a3c35f892706c214cc985821684ff0d8c499826105e2023c5d4892906fa1b7c199824904fe14d435f427fa7fa0df41b1893304c20bc40478ba90dbe0ccc9cb82472cc2591c1d989df151e085c470852d1cad09261be836312660984178808f17521b7c1998e3b2cc2591c1d99643124213dc3ae86450c9e2a3c31b8203125215fc2949611266a0aac7838e511de5023e49982f12cc2591c1be8363011e09fc12487110e161e6c7ae8203160204741db848f01d61252124d6470b9a09fc047824912660984101811d0cd2114c36e82f10d7e59849fe837d06c613e4101811d0dba147ca64809917a2125a13fc3b3049231ec04785cd0dba24cc130824705e25984b2393fd04fe1c34385871d0d7e139c0858bd10aee05fc24b81090bf2085c87983d11a7117e608c91348aef249c08f44e7a7fa0bc436e827f011e1c343cd824906fa139c28fd3970c0a0cca273d3fd05e21734385808f0e1a1e6c49982612cc20d8c0a88b01031a022c39a427f876609fc268c4030e4d0f46a2a8d6c84ff0d8c1be93fd2c8e3d7404782490b9a1b74499826105e259841d9827f272e058c725873b0666005401186bf17361c44155879b0bf2335213fc36306fa4ff4b238f5d011e173436e893304be0bc41d9815504fe2c1c24782e101d60634aef85c32a2a270c268851f143218fc6a986be84ff0d8c1be96471eba023c2e682f12cc209fc33484530fe202140498103092909fe1d982490b9a24cc12382f12c8e249c10b408f9266097cb23837d06c6023c17083b71266113c12485cd0dba4ff40a3824705e2591c1be83b30e161c7435f84e707a24e5c98d820d0e8e2c9413f884b10a220343c8857715ca29fc6548b4c84ff1ba4451827e8e8f173445182ab13c2250c3a3857693c340d45a88ae918e62a140f68661059e365a4a1cae316962784330810f28c2518a3a3c8150eee203c8cf9463132e260ca07897887a34ff417889332cc2097c047864702a22bdc064421798f6042481a87471fbe2b6c10b83d08e8f31ec08490351526085c1e88aed15be2b649ac8ae287a30b3c89f42179ada489ca2a8aa0811f24cc32686470492173436e825f04c20bc4b30964727fa0df41b183b3016e02ec10b870b0e3a1afc1e883cf0e76115c417808f031a295402694850ad22f8424c863f29ea1c9c3a38eb72112436c2109438842f02ec05b893305e259849fe837d06c60ecc38b86cb042e058c4a180230b46119c20194df17c60edc2478498842f02ec1b18155010a) (ReplayFast.packedGroup 6 0x1441d383fc80a34a8c38d8203236610ec1b188350dae1b246f4847500a20d6c0e18f5d05660ff621b89b6856749cc159968f0c29014635d82f7086e10a41fe89b726fa123c02844758e3646cc1b1883506ba070c21b8614887744c449c930108e90fe6045810b07f2147411043f9861a1c6c21488348487090c73f431586c60d7c303835c828713bc28e81430a790c0609b8ebc84eb22d408f840b2a8a13bc7314243802a0064a9a812c83973c4c78a840f1e1d022e12181cb06021e9c045412b820242d2045c71b297a0dac045812b19c61852095c36b236626ba079c5cd0bee4584328408b8e3652f436b86fb251217348d986c92a26048400b812b05f617ec045866b0ffe17dc3cd408b8d921c6c36b86fb23661734a8994bd2512048400b812b05f617ec27b836b1c1a484c9d5891b0116136c29a80f31356091c93985f7244904ae1b591b30e3652f436b86fb25121b242e69513011652a436b86c90b9a544c90994a71c7e4eac26d81c302b210242fb9225048e03ce48d810b01e630d4602805d062903ce0fa827525fe0174568408b86d646cc9858c830b364e94079808b09be1df48e593ab01ca04ac1aa80cb0cb10c06121830106190c565a38ba88603072c3d38c8923661c6c36b86fb1b32182c32e81f506022dfc5bc811307ba32fc3538a6e86031c6c36b86fb1b3231b438d86d70df6182c08982e903ea197453793a907ba1edc40d85e10d3a0c04ae9871515ad0c0653783dd1892310447d420ba3ba30e20e5c7a7039646cc38d86d70df60c046cc8b4116aa2cd41ee820b0a8a2d4c9858d4f087e13642ce91db188e310a105c3dd0e361b5c37d8d990396352c30593df1076082c57f831514da2d4a18ad27d2071082e23584491906543c2638b5283971c6ca5e836b039630d402e831519c60fe41058c831c4e13245a943f9a36615242a78b3f152a2d4a105d2a306d6338c61a805d0e361b248a790bf04062a7c2468dd9059e35ec6fc826b04160acc6f843158dae1beca5e8c3525122ccc1f78b3f098a15241eb8e170a46543a0e5c71b0dae1beca5e92a306d646cc36487a7251210ec1fc930b1906166c6a78aed1056072c2ce84df2756476c07595bb1356394c7e383150be619621fcd4bd25120fbc26d81b716520fe452b911888771c6c36b86fb297a1e9c94483ef164610ec02e854907b6385c48d85231a9e28f45a9443ba5122cc21fcd4bd08d20f6494484db07de4462121c2430bd20c3638d83018dae0fe2045c59b06d6320c9d2956709be022c2fc4243887621e40e491b31b320c34305871b0d922bbc2e481f5129a090c4188aa90f76044c4238301154a3734553430da36607b43d08661061a51b418186a50d42182c8d981131e122df2186c7b710364dbc3d08b8e8487084417486d30b9207d44a6882710621ed43c987bb061a090c09893a89adb4774930829c95ff4a8c1d3896b2446484c8e8861494db1c6c36b86fb190610bc31c443b9afa1e9c2f48d4b0e361b5c37d860b23662bfc59c82111ada2d4c26390ab09b610eca2d90a714da2d626bec71b0dae1bec30591b315fe35b45a9854f0a8a2cbc6cc8b449adb574c5ac851f1545353e1b591b31906061c29181c30c29352e8d9930126da394a6a3d223242534d677f8f05081e3c0a67dc48909b533e63f88f8299bf21f426d4cd58af641dc1178e06997f0f74a57850a996727c408a8c6c9953487c5e94c7d8c3e32324dbc9b71cca08e41198ef498e7419c84882311d7d312e97e8e0296eb08445ba4c418a8a3102416c82d1405311e0a081371b45310e8198dc302723d9a4f2cc7d13ca38d45c24c0188d6246c28e4ba99c4e246c50c4b9f8e12337c3dd9628973b0f74b25430186021a9c7b04b9b8daa53925c6c36d13b92e0e36084c729661a547c84b67964a1b925a8c1ed11312d2e040888518692d1e2a7854918c90f461e8811102262592596c54725410d261a492cc8e8f08e43a347d5acc21f5239ac36d0e692cae08292f08e530db439444738b9a11ca588c61f26492b8e3598ae28ceb03ec9ab44558cea1152583c66b16212be62e68ef095ef1c745a34aed807e3f62563c66b158d2b969498c4a95c71ab482c42778cc209da56fd44b290919062e6864095b70f741ab4a958e3a1b2c2aa8b1525822c0c0cd833d1b362d223fec6610ff903ce38d855d01e526a601789a91e510d3e36391f303da432213fc34f04fd2a161c485e487270d941c945ef89de17ba13dc65d188d05ce542866503f20b4413d86c722ee0c0c0b99318950b07e4332937294fb348492980eb210249fca194817a38e01a49198816836706cc4234a6f8cba188c0fa93f30bcd11de3138476945f3e0434e888494333cbc37c8f4c941b37cc37c8dfa93c31ecc6a745af868236ba066c0cd242216ba4e1c16d1259250e891898a8fa31f445574933aa2e50fa470c65d0d8649c2458c8eb09e23f143b295c09157003c0864877aaa24a5a3fcc11506ad0c4e189833c8fe32a5450689f703f228aa3eec421151a2bbc0f68b588fab3a3c23a47d3999241e23e8ca2f17191f3e2798b9c8f1f2c04ace477d831213ac2fcc0e50bf115f68e38c3886ff15f439d425386c6094c1bf835c89af135c8dd4765808a03e40bf811a8ea31d4432e8b588ea31974600418b86da02740c587308e8f035c893802f20bd)))) (q (q (ReplayFast.packedGroup 6 0x30c05b830d05c201ac66f8b471db222344ba41438dae1b2408f84ef016614541f682b304e904ae38d86d70df646cc09581430a9e2974a5e8a650296042c08f81b7085242a48b081cb098e05c44b389a112e505c608581bd28c205f403f847082971b5c38d86fb0256050c2a28a770a9e06cc52e41438256169438d86d70df61b240a194bd14ba136c264814b1802389c0b88f4d0276410a0b8c4db029613bc6ac8a6502164d042fd414382561c6c36b86fb2366050c0b8810b023e09d421490a914ca131c0e5ca23134229820b8ca65098e25bc511810f19a652320a1c12b0e361b5c37d91b302e206dc0e5814307a20fbc5298f3e839746cc36b871b0df604ac2178170836f10bc13a41718d8e1b5c0a58d59028629940d9810b278652344b3414384ea14740a195d722e6090a0a5c11f07a23d32095c12b0e361b5c37d860b2366052c63289751712298c540810f259a198c3db919f103605c452e83d9059505c636b871b0df625d408792cd0f6e206c8cf86630d8e182ca5e8a8325ea0f4c85481708297052c6cd8a76829746cc944811f07a2289452f8a7107de294c3318cc7291904ae535871b0dae1bec30591b314ca044c0958adb145504ae4bd95930f6e1ee440d8807151a38e4351850a8203022c02881010f4e04ac0a58a8682e3165c53c414b82261c6c36b86fb0c1646ccae9882b1da6299450594b5057a28aa095d1b30e3604ac36b86fb18ca289452f8d4f0cbe20ac76994dc82571b5c37d8d9925110406045805102021e9c38d86d70df63664095854514ed04ae09584c714d504ae38d8a65236652f40b88113025628b45448a6705d20f7495c412b82261b5c8d9814b0b1204ac58e839a8257044c09581911d7104ae0958a2282e31c6c36b86fb1b3229da080c05102021e9c52e854f0b4a1c6c36b86fb25120fbc5298a5f0986136ca87410180a2022c3d381010226140452e854f2366288c1748a53257104aea528a60820329742a7871b0dae1bec30584c307ae4b8c40287eb083d022e0288a1e810317145a94051a5461c6c8d986c90116014436a86fb0c660204080812b12ba48cc8e380691236019c7218c01037202dc00b80150be205c45a981b703960c341d18ec906010c36883856e86031afc17d835116563a34446897c839713dc39d8b2f111a1f044c741718e3632c437d412b82e2072c7e48221025601740b881cb1f92364c2a48b4482571c6c36a86fb0c662cba035c71b0daa1bec31991b30d9204ac0968fd1016e031403585be839705c436a871b0df618cc5a98b2f00ba153c6c98fa7044105c636a871b0df618cc3648841081217f40b88b2f16a601742a7896b03e6132471341718be20c0408f4101a3661b5438d86fb0c661b2461a899500ba04040b8811f0be2072c2a78b5306034afcaf241cb823e1b24a89811b1b924afc0de8b5282e346cc38d86d50df618cc0808c3500ba05c41808d9282e3153c2a48b531f922cfa080cc3512ba48cc034891b00ce390c60081b90172005c4968b3f1a6a088c2a481cb045a3c92040c0510e361b5437d8633011646cc0408c35060204044ae923300d2246c0338e43037202e400b8d350446072c1168f251e3e103c79141018e361b5437d86c9020217c40b884ef0c2a321caf241718202047c30a410186021c6c36a86fb0c6630d48d986c90386504408f8101061a21f410185c50b823f4400a812b0b4e17cc0b8805d1302360a186d1b30e361b5437d8301282218cc364811f038630d42f8853702563cb409684e5061a2d1c76c430d98ca2e146388b47069104063198c350202136c602805d1b21040620386330a6e1b242df95e1025a13ec08085ec8603042c7d3892c8103014436a871b0df6022c364830d0442022c36491b300a21b5438d86fb0c660c3408f81f5010201a40338e43016e00547828edd025a0c02040c08b00a21b2436a871b0df60204186811f19262212186c4ef1f4e5844159c5f12bc90a46a89947705f5020636a871b0df618cc305805d010210f213fc1f50c263e22028c30d0e3620d46cc8050836710a428e40ef80ae578a076cd831e0a050476e4051861a1c6c41a8437254646cc13f81c300a2022c08f83f90dae1b24ad380ed040626dc1d392651b1a04b4010801501de553c1fe829103a606cc42f945302e106ce6bf822f1d9d03b636492a323661b5c13f83f90116047cad381c300a21c6c18688350c1600e407682c7074e0acc247920100fe36341fe81b308760a441a28edb1afe050476641b386f2487c17587b90eea11d463689f1191223ec0be81f5028206ca23ac2eb0422567c5c742b3a366047c36486d72b4e0acc1fe843b06f32f64108837916c510eea828b0c856746cc08f86c90dae569c0e180db05660ff45ad843b04222bf221dc70516b608444c38d6b045e27021fec3fd1b090ace8d9871b0d921b5cad3883505661c1444240ed876e03b48e842b38386047c1598d851ad627ac108899e8567070c08f842f05650ff678a81411dbd0ace21485370b7e279476c8ce70282319c4d68b7c84ff022c08f827f0c290a466c3822f1ded09fe38d830d086e20d2076c0212446089c4db40518116047c1fc830d00a209fc045830d0e3620d41fc92a3023e01448d9843b0d920e9c96c83fd086e10bc2008e8f052203b2028d1b3254610ec38d88350406) (ReplayFast.packedGroup 6 0x5dc28b8117003a19042f782590b62195c25a9163036746fca80417787f244843f983a3276e0f4c2ab80b3008613bc16a902510fe4cd40d980fb247a3e8c2278ed102ee0d1463f42d587f244843f983eb07c6155c0598043007213bc1c7825b05aa30c435d86b3070246240e194ac871f1fcc1fc912107460fac1f18557016613bc1f3838f11650f9e63f89ed037a0f9a0bbcb8b1852204c32f817687cf2d5c4f68c7517aa0f9cabd4405a49a0a721fcc3f90812107c202440987f20e8c021841f02da1024646441f807219ac7e487f307d60f8c05981170c8200742f782590b620af432b84b522c6473c3b2910288133f243f983eb023603e48e7804302da31ec1e9889a880b0fe47e487f307d6046c07c80fb00860e8c0598fa32cf2101442088b2880b2d5c60689ed0e5a2f521fec38d0c890fe61d1803905671b2c1594177989e2ddc0bb83e78216145a1d1c7f30aae010c028839b8dae10a419b870086f3009415ec66b0baa0de200ec66b003a01ec05f88cf15f20af21c7c66b040e076c1bcc25905790dde01394772c250d26a178206868b11e46284331a9aa155c27785152c22006a195d11f16d9006e00d811a825338ac09a8fae8087010c09443158b2a24ea180c66b0486195c03d8027116a0f941bb424380fa1ec2021c0430cd601340258045257e090c05984970932116c6c4424380860134a2d8043009619ac0228039053a4afc27782430aae100c20084e10c6e2e5a121c0430096011408c88b3257e00e4335829d0d961c5c26d82ca8087010c17a82f305e21aec33586df007213bc3658fc9025238dc394824317e642847e2956b0f0250c4a6a853b11660a746c482cb8cd61c7c6018727075a18fc87c424380860bc409487290d7613bc71b8fc90cd600e48b086510cde090c02783eb009222cc14e88d917923c4460182c7276e1a3a121c66b00861aec27781291c6e4584328866f1f920bc439482e70a3a146429f8559276e4cac1218b251166348c37481e91b5a204a15ec6531216195a121cf1118061c9c957412980860bcc17a80390cd604a46b880270d7636f41e484048253010c17982068087010c15e85590aae04a412189271cd6387c02083410c76296484b42b38e3e2772021c2bd0ab204a4735866b0dbe00e427786cb1ae2010c16589e880870af409482431cd613bc28d866b0ab2155c7e4804900862db4159803920a90af61218fa68253090c7d38f49048639ac2ab82bd002a04a431d8a5900ce3a0215ec5570486249c2ea84ef057a081c027851a857b3d241218fc91cd6249c33586df007213bc3658d7113d238dc2ea866b179a18ec52c811d191a0af414e91c7009237747e28a5d18f629a43088a8a857b04744ae8c0309b638ac7a8813b2089090e49385d51cd619ac36f803909de1b2c15e82430602155c2aa8559062a0eb41d2858f179a0caa18ac5d30baa19ac01c830d009600fc022811916da0ace31d82b2861b009c95a811a860f2d4c4c981bd1315090e01c84ef0d96161c4f4811904850c0615e86df0cd600e427786cb0b1e35c464389e8857b249c094811700360af43f98472857b39ac2ac86cb09de249c16581290baa19ac36f8039057a0ccc8f18bcc857b2f2c7bc42b38682496452c90531f65090e3358587116a1f645ca811a803713ec09482f50036008436f82430566100c2158429057a22f4ade83010e3a047c1f38f8b24462bdc08e838306660c1c6648a8f1f3e4222180c24308520af4ade8403059704a417a80210dbe16bcb3342bd857a090c09482b3085210ac20182cb1376414431180ec859704a40288a8f01d90af612181290dbe10a4212840109f6100c21380f9023e1b2c165952502521b7c18082f500422b8c18682bd06650c360d78bcb0c864a72180c4fb0252008c00a801b004254945cc83a710890b2e36581290dbe0084200840305ea549416581af0b5e20d4387872b253a2ecc327835f24810b2e36595250dbe04a427d840300420bd41998845057b562c5d942b38d9a090e27d8023002a006c6fa88670d9631741c740ed9c42301c07641cb845e41fa0dbc051067906ce19896112772145a0b8ce8f06b5052e11895ca82870aec9b682948257082c08f41018172493a076cdab02823dba045d101280d01ae2a780ec80a30144045810100d503b62648c1e80d701ac09591b30e361b5c37d81431f4e0f44076887d025503b68d98a8d01da33e451640ed85d22a448118a0a80d7052c09591b30e361b5c37d81431f4e0f44a5e8a5d00d615241ed8cd3145621f47d894b480d71c6ca5e8a5d00d604ac8d986d70df6050c7d383d110fa29c410189ff03f234d429180ec829701ac09591b30e361b5c37d81431f4e0f443058f3f029652f452e854914e24c1c43e89fe829746cc38d86d70df604ac0a18fa707a2052c43e8fb106ad052e7d381b680d74a8c09591b30e361b5c37d81431f4e0f4430583d300d6052c0b881cb036606de5398a2514e24b344c487b6836706cc0db41cb928e41920dbca7b144e4c1c1748a0117f600e43368545274a29e20d9c1c309d22c5c81d8a2b14424c1c18a825b13ed05c64bb930710fa258a0a5c71b0dae1bec235812b2366050c30a406b825646cc951871b0dae1bec0a18fa7297a101c1fa8049002e2f8c52e83d108d61b242f88615038614dc29a812d23a2)) (q (ReplayFast.packedGroup 6 0x1c403782d5014a452c1598b5310ea157c46a811100d642f40bd42b380e201bc039879f0f921f2c3fa87751dd6222c7d595210cc20aca16ac05105aa156463242d580a20b543cf87c90fea3eac2ac879f24061c140388073124a54842bb887d0cc2231216ac0510ab2235a159c88110fa21c2148c6e1021a0c3c14280070566198c0d6810d05220c3c16a8ac115562b3c36886250dca21443978c230d260b4c41642d585aa0ace0d6810d05220c3c1598acb15762a9c56989fd0da2153437288531042308c7a542b3850a0c3c08686e1000d0a16148830f05663194a658285183209ec3128b2c85670a4458483090a8618941ed82b286130a4418782d5182e2dcc2a6913710962dcc59889e114bd0b5616a86250bad0b561488b088567197495042a5868e0c246b4883685230a441528285850a2e2478d8b80850b0acc33181ad050a3194570861f1706367476b82c720b62f1a142c66307ba0a12159cb531e362d12152c2910cc605b40d680650fe6100c1e9890115e10a7e1b684d517c21162148c65d061e2422142c61f125509d659285510dd1026633484910932026412141eb8dc2110a0d6c1ad04ca1f720d6cb250cca3d8a0d2cccd19861a0466c416387060e12099c661153d04b636393c281e732a45a94033806601f42aa800709e63e9495f8fc9162a010c01c84ef0d9603cc36d85cd1cd60e3c14840f3962a001c0198481003a01f42aa84f300ca3e9495f8fc9008600e431a8a590b7e1674725824d0ac60cfc0d290e28067001c3368fc90aaa019400e8043006601dc04a80f30b361674064862b094a1acc13a40f3800e2c5424585550b7d00ce003866d00721b2c24a85b9000e19b424a92bf162a155400e804309de1dac9b4866d0c824a1432b82590f9d001e0218339000e007472a803300ca010c58a82d4810f0de41034033800e03cc032801d008600cc18a801d28822c5473e804304ca136c096403381e639f40038065003a010c1329019010e406c2368033025b406c069806f1caa405c6db805b081e104439f901d2042560429685251f9653b47b2901f2012405402a82a4810f00745a484da806730d40b68c1a800f03cc03280431f9204b419f82d500ca3f2400e804309de0994365852d0a56149400384b122c241ec2298e6b0b9a3f149a491731e66402c17d4007800e13040748ec0800f40647b2901f03423b9407880551cfa00cc003901b01a60a14236829f010e1d0c3ac812702663dcc7c9413386e62fba096cfc901e6019400e804309de147481295d7026607ac0b1812d056606b2096c01d0a3a575c032902509de010c0798fc9026607ac09642b3985a0f048b084ab07e6013c45982b3069a550a159ce6d204e279a0f5c0c509ba34f40d681c305aa0cfc003c8bf1dca406c80f8e7d1f72001c80c41ad9d0e14f2099cfc900ca010c0f581ad067e0b54772901d02663d920f5cfc9204a52aa079c0650f32007402180f31c8e392405b81eb23b60acc58a82d51b6e0c5661a816d18750ace289878283d7010c19f40f380860cfc7e48065003a010c3cc80f305aa07ac61a816d096d07ae6db80e5098103ce3cc95d71b1e02dc0968ec080cb0e8c195804301e60acc365801d03d60c0401c84ef1206019428a866b022e190418a8ee70db60c8ca8b886d205d0cae00e81eb007213bc48180f30a2a19ac08b86411ea90c8e021803909de1b2c36d8e6b071e0bea18ac33f062a0c8c55e85531c0a0174a8c4323871a0cfc6fe90e10282405218ac33f071a550c8708dfd02820ff2159c4ef01e6145408b803903d6240c15983151dce0dda18ac4ef07821452159c01307820dda079c0f30aaa045c18084ef007207ac48186cb0cd62774320874904b6187438f807d1b9e328474740f3856607ac65085130aaa00e400e84ef1206045c18080430d9619ac3208ee7061a0c8c07983150a5614947f58907057a009a079c01d0aaa144c0f58ca10cd60c34365803909de240c03283ad01e50c56021803909de1b2c36d88a305f607645d7430d813a2afc97640f38cd6155418081eb003a136c6cf85250c7a3cb407942b38aaa00e418082b280cb019407081888603516c46c804309de1b5c1e08117007207ac481801d0d9606cc100830d06ee1f6488f8731126507ae27786cb00f20e8c08c811702fe07ac36b945b078206cc01387d90e1a0caa165c0eb09b619b455f41eb808607ac19e82ca83d70e8c08b807902321d7433580430d96155458a81eb062a096c12c82fb004e0c0457294d31cdd0c5602181c30aaa0e8c0f59121022e01e408c875d007219ac0bf801d09de440c32b8e412aa24f1c4318c112c02167418a42cb8746045c03c81190eba1b2c01c89dd0cd605fc277871f0596440c5b68e4105b214c436d91751b790b2e365803913ba1c7c1d1811700f204643ae801d0086371412c83b1060209f426d811d05950e8e277851b07820e8a1f3cda713950e8e8b784ef0a36007439483f2871f45d42ea8ac6868b0cfc81082d5937e05b44dd41b380722fd400e928882ef0cf487c401d88061fcc1f583d300860e8c1fc8177021a323400e94d5023603ec07c8fa30552226a00ec1b309de155c28b81170fe60fac1f180b306f20074a8e41b387f20e8c02188cf0bde2eac3c085b12b0e06ca0bbc3f907461fcc1f583e30aae02cc02184ef0cd6) (q (ReplayFast.packedGroup 6 0x1b0413ac8330e06054a077c30101de2c541e98fc90216010c5928b670d361a5c13a8aef26c620c43dd804305fe2a8a13ac30101de2c541e98fc902162d9c34d86950d2e2c9413a8b590cc22a7213ac661232903be180804304ea03ba180cb250dd2152c5a28c6b16ce1a544428a7685f729dc0d6c885168903be64081ad15d5000600080ee815f0004057419d80020672008c00100210b2e0008752857f000492342bd8002208a15cc0010ea90a7e00087a8850f498c56482d3141509de95f801a84e7010c2b4426b9e4e04ec6fd422b910a07d4a434143a6ca050a0efc22b2262077c99f425d9d0a0f6452341ef96021e3cad7962283c71be465841b38f3a15640288336834707d45ce418ba5a2188c32e81f524ce1f6a0a9c15318ed05ee5068df882eb4c9c0b4c1131d85054e5a68a7f110a1a743508ce4815b09bc056826b20c5043e0878233047e42ba087cc3721b50416206878481cf01a481080e7219602ec05c91c71d5a350c6a28d4100ce390c48d8017003241e4798840b0bd23aec2bd812f04463e7419285350a7100fe01f8103a3ba0da44ae8e43149e0a72030c1bd1dc900fe20191dd04ca0e5c08190211d5a041416d8061007e3cc409e812f104a24f487d8f9d0e8a06c4294877b21f230cc87f410582060da48658a4f1ada03a43258a4121f1040e8e48a8e814b2bd450e4075838e3192039c66908c202cc45884e709e216441f28eb3129e292427c81e30bb501c6085818a800300044ab88a71676238a037c66908b60974328406d90961b04938406b823e1b2caf2400180d62454000806d115201b4081800100e201bc0dd810f02ea1dd43f092d1112501b6081806f00e60b4413b87890fbe23d2000c06d000201c403a806f12922244052893f1baa20543bb8104814b257c05289510e3206ca052c001112201ac036807100ea01bc4a4891511c6070440584e9127e010c0f788f280db238c081895f00d62454036871912a237840e087750fc24b44453406d80da24341b2806b122a040c038815312a237840e080a50ee224fc8cf8803024a17744ab415380da24341b2831512bd040e0008890814b0294ab5406d800222444af806d02a62544847810b0205054e038806f127e0a1c3e58775020b3bac471406d80da37843b69203050d01b60358914807b1b0c98b400192be01ac01e8001122a01b449a806f00e6232c47186c7065501b60368001095224544a888cb00ea01bc03982770f4a1fdc1a3406d8002232c486807100e6238c8d688a6800301b4000807100ea0c0415e406d820a01b4038806f00e6054412d8e6880db054c58581530d923734082806f00e601b41aa8e9326761bdc73d8e59026e3a5a036c77302a601b412f88cd0572173a036c155020a054c3648dcd00da4bb465b804d20b901b6036815504e605a424082cb0b1505a6334806d13a612520abcc6502262d4a0a9c1a3000304141b6800102b20622000c3010001040e0bd88e280030004082816902a6055c336836d00da01d4037807308c223ac1be84951d2a0afc081825904e60a74522856082d311843de4001820a0db40c4807500020414037815300e63a547b48eaf1d0605a41cc8105053e00064988000853f13dc1b6818d00ea01bc2bf8e9b231635dc03a806f1d0601d403781351cbe14a40a08eb4800319ac0ab8301020a01b40008c5b04aa0dca000c57906da04140a9866b17fe055c180837304b2193cb3d87810af24554232806d02ae009c27b80b90d922e34335815300de012c01f804d053e0bec07583790bd2000454d86f71aea39f409a8e5c800301bc99b83250af635d47538ea31d1208bc209800086f301bc10e8379266e3aac2bd8d751d4e39f4744822f0b56227a1bcca9b0dee002a1b9c36d0536484c0c642bd921a252449f8dd5102a1f34143c79f11c5041604e8105034701c403a81a312a104160828951057a027414384c7125d0a1e1b686c900e201d40398fe11f9e0a1c140864d0e2e3f4c7f4867f1fae1bd47f342bd803e48f20b4c07100e6244447b865f2a422342082c1690e1a041415e815302ae024404b86410ca2195c12c847d08b10d1e7a3892e864719043a442bd92a202740388075034701bc4978301129224fc7a388111ba90416082816912621c3404b809d0346542422c84630c8207648aa41a3813a4582082c1690e1a01b40c0810512a106060488097013a0d840a8815504b625143c783790c822cf2082c3c900da05a4498801f0e1a025c04e810515f6060422c8d2108cd0606048809d057a16c40a984630346458a082c09706da1b2412c828104aa193c01393b12276041435f86eb0db21b5437786ed226257eca8c902682d31b245c6403daba601ac05283470646159c9d2910d007a06040b48615089256f20b4c36726b605a201ec56706ce539c1b9803d07064d6c8b0438380e201d47f18fbd028236ca1b9c95b00e201bc0398e690f7a1d2c3268e671cea17ac2178e72868f1c64a71832391c6157418a83670646044c0bd88f90a923e1442b88fe86470d9c0378073068e244c45c832311f90d1e9ad871911b22c540c181810b8a455c3de432b84ee198489e43238f3e1f243c48276862b02949d2406b80d6257c184c55d00a10b56335825b14250ace2af805082f71f1c3cf406b92be01ac052940280d72434028871b0d92) (ReplayFast.packedGroup 6 0x34cc68782671a49014e0ee8053006217f43028d5b0d02359a0eec053011217f469940538112014c0188d2f0cfa181469b4053806219fc34486051abd00c6018840300a505be3068c7c81a314149d04031859600c2029d62b00630a0421684ab050200c42178d608063034415c8281081a08740298089085e10946998d0f006208e406b805f0e6e1ce48f087412c7a34640b787471a4905be1608d0f011234cc389871103ba0ac40728cfd053a32e488a878d02de33a2158c07b1fca03b2068c281081a014c2128031057210bc68780891a6608e406b805f0e7a07dc39c87410bd20874389870b0e22325429982bf008a034415842bf9a1e022469987130d921c4414e8cb9088633241df8469128103460448d3301ae08e415f8d19054626a41829665072e0b5c06882652c0a32e215fc6af2a8e008476a42b98d92329431b840305031b2415c863f194a0a046b042b98d920ae431f82be85731b2431f8ca4843b08742168cdb1a860224389870b0d92492210ec21d05721b2467542b9994a358420182818e261c2c388843b05020b240268c950a65087615c8cf3194a0874269843b065e35848ae8280865f329415fccfd0a5a04d4670421d8e1633cc6a480891a661c4c10e83b719fa0e643658bf922ba10b46a9843b07ae1d3c5f5421d843a1c2c2e082b980a60224389871105720a7400f82b08573014c36486370fba343a10ec08919e634cc65280531a1e08e406b8d4922ba00c4389870b0d9233f41db821d0e7a07dc95382650885087602f81410a4a0872018c031193e00ec64b4053857e014a158c6ad0e222e443284299811208dc11a8c9a80a70a64b1680528533014c389870b0d961c44217842d194a358414c8533242603dc09c8ce08533014c217842d2cd104c62d9820280a70ac466d843b01121c4c38884ab0596329469980530502035c10e8203148a099420585e90a4a14b46b28ce1034204c43028d1904660ae42518d57090a193414c42b985460ae48f4829e82631ab435587130e161c4430491e3026214ca165c6c90e4d0ac615882bf1a750b26365842522e10afe02780890e261b2c3888203148a081c1fb848b08090ac60f486c9040632741588ceb1a85086611982a30432132a158cc8f0112349c13286c90d9608fc3d190f30e721a143a08b25151629d41ee857514d220e44bc809d195d0a0620e84151aa508766a884171ac100c6018802f1a11085e1ee850281a71b243b1408981a60224364962481a7034c044870b0d921b2c201852d0a6e1704a4282111ac1034e10e821701a6022435586b1065e0e9cb13421d811217f410b821d06360a0467e8ce10e261c2c3888135025e32948c5853285031b242688088843b022436484d11a85085e04484030d9218fc39384ec84231b2426841659dae2d62069c0890d92100c31f87270682350a044c6c90c6e1b2454780d31a8633f41d38d49032a1b240448c8d0d5a1c440c7826505b2059406291631c9a40146b39259091e1fec68c8cb91a1e015c01a80cf079219c415880c510ca0b2c23487d708ce15ac2d085931ac905960698089031e0b641328d4319fa0e9c6a4819508b21ab435887130e22561c24d8e4d1c4a1e0492c848f0ff6346465c89371a1e015c1568035019e059415f8ce90e8205bc041418f8d92085a069c6c9151e599492980890d6e1ab435586b10e22571c10e8ec524825562044c18f2c560dcc428872f10961ab438895511c9a08442478cb924b2346464882c70cba4e2c34982810112063c5ad408981a6128415787e710020b24044873f0fca19ca140c6cb18d908460c7962b0d960dcc4258c6719221d44afb418f8d922a3c0c786ad0e2255447268459050212c492c8d1920f60f24108842d22b23584652814119f908463268d67055e0f0c5c7821115190f0e6ad840d0e220c142478cb901a61fec68783c3194a5a3c21a842b2c8a12648b043c3839e08bc84185b685031ab43889005097219420c7c6ad0e225544307818f1ace12e433c418f8c1e324436786ad0d961c44aa88e4d08b20b1c0c793e1109620a44c6865d1f22252c5a28c45097a0f4c3f3849905022b820c7c7110d5a19bc328860f0d9e1c4c38586cb031e11a441e83dd192a354c29983c31855063e307818f10960dca0c7c60f0e221ab433786510d9e554472682c7105211ac132828104fa32e4687803524b2346402b82af096219747c8894b097a4d141e9818f09325a3c8628a6a88d720a43ee891688b31ab438888ac887b356c652843d0875114e36482030d960cf464e8d070af633243f8822f021a29c45f88a1a887b49a42098d5284ab0954aa89102887729745a58b2e80c3047c030403da5a21f8c01e40978122025c2f282f107123e8c30e81550eb9109e7f6916e85ab0b542e6861c81a3034413882d6883f0b7c831440f81de212c3d98133108e239a204c07b00fa3f321fec2f7123d09ee5a98bd304f6317a142c28508fd0fe63838f0d0cc22b721c1c65d07050fae3a88d2287bf0f7c41943a39c9e2972137c26f015a1f0c74c438f84061f4a1c1c6c107050e1645981e90f661b044198813108e15ca1c1d22d01dd0df63708b1886f333746e0437381de3b2a036c06d01dd0d1e37a86f71c5d0cae1b3882e864b19845a8422b929a4b4c1154315a32a1a9c72d41338cba04ca180c0ef1096))))) (q (q (q (ReplayFast.packedGroup 6 0x1c921e1c00d08dd0ee60068dcc875b003494043a5801a0e921ccc00d12510df6006853886f700341bd432f801a54fa18ec00d17710b5e0068aac859b0034af842cb801a0c72164c00d229d0afe006892085730034a8942b1801a347a151c00d1e310a8600685ba853f00349a14299801a0eb2148c00d12390a0e006916a850300348ba4277801a1c5a133c00d0d7d098669c948d0fa1093ea468b648497093c840421d8cd635cc2f2825b150a0ee42594219a01e3c3210ad41b1c890846077884b0d820f7a106c113114a4f220fbd1210065065e0228765221d01ce0fb80e7061e0fbc0398197052210ec312816d0d823094374884b10aa21343e287e3041a2e045a28c452c2e5944331960d15c207a40a9866b06da0d84b0f8bc0841b1ecc9ef8b7b274e2ce20cbc0e70522065c21d80e700e62fe42a3820b0c4a0c3c41e8bee84171b445b741f781ce0a440cbc30f169105e6006942f097d039e073807303d5039e073802d805a2e3a073c06502f22d62039c0e700e604340bccb8f17e231aa039c43b0aa601cc08680e726462f92039c43b021a065c03993bf16e204343fe8aee80e704340738179277e2f940868179277e59cc425819701ce042c039820b06d6061c0ac8ad518be2f5a039c0e7021a05e49df88cf00e607da105c4f1116647546ae4149818e05220cbc197021a07c407393bf03ef2e3c2b889ee832f07c408686e1277e1c9c31f837d00ca15a2014c279114200a40cb829e83e30034a7f40e7821a286c370863f087618c4370833d01ce26420f0c6d90df907761b68ce283a71974311805f05a623ba0e2c6170875069604b8e3e831f197413441658c461ad2098c54f087503261b382f107120d64aca825f02a2032206fc4cd14b5034e262843a819b0f6c21d40a784ee516a052c00d23f502263a8830080bf07d44d2405383e20b32018c5d50042098417b83fd0bb64f5a016cb25005a0c14368816d0dca212c3d992cf13dd00b6182816d16b100a606f81c50b69003600687110e2600a41018041040e075c7df4029805a00a400680890e261b243888031088e110422591dd053a12640c78cc91956034a018c031192a00a400680890e261b243888d0d1992477414e4031801a1c4c365812b0e2202243898031053a00a43648f5e805b00a400680890e261b2436587111c86471c2be829d1ef900a6365802900a60882014c029001a1c4c36587111c8615f440b88b280531b2c00687130e161c44016805300523344592853308921714228402d801a1b2c223844b005a014c08f402d81121c2c38887130059014e365800d0e26082a018d1dd001900b66618ccd0d1214ca014c6cb023d0036029803101121b2400685e9014a03340538c9b1a3a3454b2791f923c21cdc014840d269a18fc699402981121b2c2db805f1a0600a401692230242330a053c6c9019a029400685e900a600c404487130e22029c101922304ca16cc00b81cd0262593c0d28d17054658ec90591e10f5a1cdc16b839702ca10349a6863f1ab50696044964f0e221c4c10185b3039a005c13292230bd21c2c365868903a607741cb81e100be00b409085330bee06920f0c7370e7a47840fb963b05ae0a8468941dd83a61b2438880890e26080c2d981cd002e488c2f481650e6e4784b1d83410af5074e364840d0c7e30f20b2c6cb00be00b40908cc48263003401881d2819b003402980310262059406686cb0466351c660813b19d905960448053001a1b2468a82992c4a34ca052c053006202240ee81d7040e013c02580a502ca34bc64d8d151a56330c14c84131a6610ec09f84331a61059605281dd03ae081c025800d00a600c43648165047e08cc68b8cc11a3218fc09f86810bee10cc6b14165806202940068053019b328c64c829902c902960ee82830062075c103804f009600a41018265001a014c10681d30e2212642f486c90d96078468b8cb51a9a3334529840d04320334182816b138602920f0c6890d0207846a985f71aa907860f087390e82016c65c85f7197508360448d2f193632b469585df03c107760068089014e07741088d3283bb02240538d0300a634540e78c9b0062593c3648131001a17a431f840d0b6e1cdc8f082150bee58fa053c00d0062029c0e9cca30d1205963408ca50bee329a053c00d00a600c40538d170d121a0468c85f71a35029e00686c900a604c4053802f0bd200c4b1e878723c21d0439b84cb081a4d3431f8d5b057e0784b1a8d52814f00c468586890d02029c68741318262059464b82331a01059611c89c88263022464d8d03045e3452053c5f71a210036029803101121b2431b8a8f194a34cc6ad8d192c9e0a8c11986811ace10f4206800d0c9a355c0538d0f135216dc182873d2cca07dc1cb82d704ca114a053c2030506099465c908b248621aa006c6c9151e18dc6ad80891a6608cc343964f0e261c2c36587111a4a07740e9800d03d2029c6468a8b122e20c43dd8131060a49b40168d470a6504c63648a1d011234ccb328397108e44a2053c6c90c6e2a3c69281dd106e092c90c8164801b07740448d330e261b243888d0f052a003466489a908860c1408640538062022438986c90e2208340298637151e49646528d331ab607740988d0f052a08e46648a07140a1a04053413181121c4c38881d50261077613282030112) (ReplayFast.packedGroup 6 0x17542d8825904aa14c2043c073005a043403686e1010e3b44077862d0cc2110c10c86690416103414240ef80da2bba043c2190cd201cc0368ed1010e03bc4258b25005a1b843608443081a20cc09988e715ce22ec1fc40878dc2110c077884b0f66043a039c073005a022437081eb010e18dc06a820505be49cc8b18203005a0d9c086811d03ce0ee40599339075e0eac22b8c3920a50816044802d03d603543708637010e0434101833d2bf5035615d822726025802043c25b0cd600b40b58089021a1b84547863711ba08141b988510f22083440c80d5119a1cd404340d583d2096c13282c705b20a24120824504920e9c06a90ba841b1b84044806d0c6e19ac0f5802d06ce050c08683391912186c5c741eb83d619ac334821883d7022401681eb06ce39e4178800f06c2096c0d280971f4650cc2c58155042101ce0168367011201cc0078e79041a19ac1b0825b034a025ca1992230b16084672695c71a42420432083e11ee1083603981eb801e07aa016c06d005a083414a806d01de010c42587b3042222cc0f4821e842308340218b25011201b4370811f125a18dc7988211068214fc0078290842301b4496811f041a1b847ab8f3118c2114c1a0420d83d60434316808906e6212c3d9820d021f043c10c420d821a18b4044837310961ecc0368b59125a1f74181410f821a01b40598073001e09ec5ac82eb17ad039e16782d31589037e2e684090172030c12f89a281130224036840301cd0226106821901120bc410682e701de212c3e287b3109a1734087815304220c0440982fd05fe07a4085811d11660db406f824729820d2a108c6c10ae65832087c10f01124b2410682f505e60b9c35e80ef10961ecc14a82fd03d222cc0068599160e0bfc085905c841b022408785cd0812098c108820d0875084633483e9042254c2106c08905e20834139806d18d509ce59285470521098e036808905e20bcc087820d0cd20b9c077884b0f66173437082630886118420683010266103c17f8e45022a2602106c10f0b9a102404482f505e61af42aa87ce821f022417380ef10961ecc086827b041a0224150804300da1b8461094010dc218fc164871f0cd22c9408686e104e6205c87d8e2f06220a6408742a185e22c9403680b318c20a460368ed107d509ee0368aef28da2d62106c21901120bd417982f10d7a03bc42587b30dba01b413d8291023a07a42288207009e146c14a8847177a150c106429580da2d62148c08905e201b4077884b1da20e1433586e10d821c7c419961d0ea10a0e133861d0e920f3c1b2874904b60b5a044c5cd057e228c044421f925a0c0a10cc6e1077e110a07ac42d2606087c21283408043008400a802301e9082e059807282db010c2214029898e3d2c014410d80da2a3206fc66b052a21dc14d40a985061122036c0a900da01940b682190153187c1488a33015205b4036866b11ba043406f82a104160a941028b130dce054a152ca3301be02a408682a116d6119c52142a18cba28cc054816d00da19ac46e836d01be09945bd86d10dca212c424885510521f143da87e305422edc15289232c3d0a865bd86d1040a26e40a9429194660c32054cb25054218041488383054203bc42a87e310962c9406f865d176e0e7417895f700da0b0c054429187060a8459280df11562edc455806d0cd61a641488bd2873b0a8459280df0c022fba1c1c70507050a86150830d81be3112150c2a1061a0bc40368d730cba03bc425880d10522c9433588ab1f460694102814708d607a40a9844f115e1782186c65d01de212c3608bc710650a8606f88f081d7267433683650e62095c4da839d25da0a84075830c873b0f941f6430faaea1d7a10cc04300d9037e06f830f01de212c1ce81e903ea0864036866d04b622ac22c439d861e03bc4258b2501523c32108c4d308be2c9a06fc06d0dc2037c10880390e3e0fda108c65d061e0e747d2821081bf0c3c45580ef01be212a1cec0ef109601b47b688e102a5037e1ce8b0e80db19740f5810d164a03bc425882901be179c1e985e10b8e0efc428872f00da054c6df91970cde12f4588406d83d6043432e806c81bf07ac086865d01be03bc42586c1001e3eec54b42758afe054a06fc0df0cde07ac0868b2501de212c33288290d820efc21085e10b8e36fc13a40df83d6043407788510e5e2c94561884b0fce287a064c66906ce39e417884d70192133c06f845b0879119e182810d02da1b842338305021a1b4431386e108861b94132884b1092215441487c50f6a1f8c238847708e607a448b82a5164111ce182810d08ee1b4431386e510aa1f8c42587c50cd6587c590447188e2187c51d44718da21b944258a3f161e27845eb43d787ae10ea237d23b031911b65df93a1168511ae0aa825b06461d2432a87350b9a571a102c15904b60d846e78ca1040a3a3a233c36d08850a7604e80390cda101414e83e1244632da1f6c3ed17f911661b294331399114e3368290854f215c0a942799b6215b47094071908e487c0f48070805309e48889039094e0a9c014400d801a2e32228c00d0b1d066e006819a8893003462e4447801a2772220c00d13d110f60068b60878f00341e34435801a17ea219c00d1ced10b600695328857003485a4425801a2f2a206c00d17bd0fde006918687bf003444743db801a)) (q (ReplayFast.packedGroup 6 0x23742758189002602d423880b70702028c4ef8073065502d61b388dd030e13ac0c493fd07fa02d405b809301c202f421281fb01924b141a8836709d6061c1fe801311ba02fc07b820708660d848df900503be07f4359857b24be17aca8f40bf88821d7436d9004817b0d9c46e84eb07fa0d6c35d82f91b7a401205ac8dd02e21aeca3b8073880e4012009c07300fa02d405e80bf0182004c0ed840d0615032e275802680e70d9c13b80c900e6118c0ed846709763eb2064c36704be0d7c1ae86bb2ca901ce061836707fa06240c384eb26fe51dc013835f00e60b5407b8bbb035e119c070864f0572149c3918782818710f42328466812301dc221408784c62d4c0fc83f880ef0d9c04881f10026030c0a88155048e021c1a9866b08d60604126838700ee162c171818d17c21d7445b8e4d01961b7405493550506143c064824306f603d2126c66b002647c418f83b6848f02440f880331c4a02440618159028e07c4123880f0cd611ac2278dd50421091e8cf809101120b9c06181f127d206063358013030238fa061c3670186096c1ae40c3812207c401980c3012207c4009836709d606246f6807727560932061c09103e2004c1c78367018603144cd8b0b09d6042c179825306ee045c123808884a70d9c04884eb03e2004c01280231b7a19e445b424784220ce41ab409181221c7c0064091848e02441298ca1058209fc0a942478e0602441c783ad048a198c12b83670cd6096c7d1835d05ce0dbc12a83ab0112091c0f493f11c7902461d6825702a2056412d85cd0cd6103c30e86570122269c5228e3e84af0e3c1d682450cc619ac1b085c9043e0a8412b8a8f058e20ec4149363122e0ce40f4961d10321c7a163c25b074e19ac34590390cde0b1c1dbc735116d0eb612d866b013a0ee4466871f074a0f8213fc45108ae0c2a12bc4c7043d081e26d82ff092a43c20edc15908d903ae059866d253e03ac1b681db14aa081a0edc3ad0e3602cc336929f01d602741b682f704ae10140ed96011eb234840f991f125da50b4288916e82cf579c0b380b72a4e1f54221426b818a02ec060847a836f09ac22981b684d70e3c179827306c2038c13f8088836f038c1c7836106963e0c04441a9a86a02220d3c4610875039604480ef048a0f6498340e3a646038c072416382160edc1b4897f059e09ac80840e586120aaa071c10b02c607c438e836b030e069cab385c301ca4c2c2ad855d090a038c007840d091a028c00a849a81c70dac38e833d01c5058e085852506d61c740b183b72ace320c1b5818703521c74354840d118200540728b0300a257742c64163aace320c072871d0d523b9c0b181b71605126e237843a852f01746e940e3877609dc071828d052d125e7188e231b7104be7cc812f2035125687b856d1fad123e3618b9e890f0e3c0fa808883d7047418081ea8277121c0318e0902763be487d413b80c6382409d9020890f15542df853718d104ee289813b1e6111fe36f806c88770b0413a4423884610ea209c4130875106e20d843a882b105421d405d80ba10ea23ec62908751046208843a882f105c21d44798a9210ea23bc4c90875106620c843a883b107421d44758a8210ea239c62f087511c62b585a288df15ac8e141678ad6059a0a9c58102a511b62c1815288cf16140a9446188c2054a231c46302a505760ae815288cb11940a944578b3e054a228c5a102a511262ca815282bf057c0a9415982b2054a21ec4fd02a50b5627f8152858313dc0a940eb816603aa12ad2c905a902b603f80ac83bf0b040ef401b809a006a0b8c36302e105263348148834b35cc0d240978cd6095203bc077012d10b632e868c881f4b243c74409845a58f21d3c367074d069e0d38f5c87f71b5c5f343f98d8627021f8c65d110d0fb61b2867687d7186428f43e98ba60fea1f0cde90ba10f7e32e838e83ef1b6c27786690b9a07dc1ef42498c4210ea045c08b04910f661ec843a879f047c4dd892d1ddd0c3e6c182371de90a46140834883d70474a4681ea850b0a140fc829085bb4fdc16e409f86ca00c403e809b090e009c18780f9013d0efe261843a87570fc404443a785f226ca0b7c089048a05bc09983390422198c88b402d805a318a1cec02d08d90e3e0168c8a84c300b4130424f805a093a1c2c02d1b750e0e016838e86e700b44df4361805a32321a5c02d19910d060168c2e867300b450b430d805a2ac2180c02d15710bfe0168c0285e700b478842eb805a3cd2154c02d055104260168108855700b415542d9805a550a16bc02d163d0b0e0168954857f00b446f42a5805a231a150c02d12c10a560168ba2852300b456c4285805a2cda13dc02d130509ce0168a9284c700b45744259805a2322124c02d170d091e0168c14848b00b462c4241805a2f6a10fc02d190908660168b92842300b4637420d805a2ed2105c02d156d08160168bbe83d700b455741e7805a26c2099c02d13e504760168aa0821f00b44cb410d805a29d2077c02d15e502260168b5c810f0d549d94073aa12054a038c4f102a501b61788266805b01cc0368ed1005a021c044810d0d8218b41b9884b00e203bc24e883281df0db404e872101de11ba038c089021a18b41b9884b0f66043c3e287b3010e01cc016806d17ae01c45ac410f80e601b408e81e917ae211c5ac40ef8cd6) (q (ReplayFast.packedGroup 6 0x6c00e87270036003c19e80070036018c00f801d00ca00cc01f8fa706821da40988e6b051d00fe019803f009e006c031801d09b60bfc1f990f9080e18d2003c007007f007c032803310824c52003c01b001e0cf42898007003e00cc0378ec1232200fa037c03309de14bc1484007800e007a031c01f00ca00cc4208fc8806700cc00f80650072018c38e8bf500f9018e00d8063003a11dc10f401f80360074007863f003d001e00d80068067006c0378007800e00e4019871f146901be007801b067e01bc1c78063003a01ec0438085162a4afc09d811b0c6a1fb407d842a810f006c031838f003a003c043407b803601bc031838f003a003c03d80879f92021623b808a80f701bc007801b067e01ec17580130126018c25e838f003a042c7f6804d08ee021c09d82d9071a18d48708407083254746fe929104a2430203dc01b00c60e3c00e8b15262a042c23b808680df0f4c031801d0826006c58a82ff097a124c0378013001e0cfc277851505b20e348718dfd0c6a3f2c2039277218101be007801b067e4c542778515162a0074559834506e6023c31a8dc10a5617c41e1406380de018c00d800f067e01ec16c838d010a00cc221408586e6405203dc00f00de006c19f8063017a007403d801b003a3f2458a92bf0276278c053407b867e0e3c38f8373014a33d47f782eb015901be05e806f00f619b42448099262901ee00d80bd00c62acc037838f003a003c2778085162a145498a810b279e13948ed8099011201ec32e80a280f7006c00e80a501661efc0cb83a900f6547a059c3af0c7e547a04cc10b00360e3c00782eb01de02cc34e81a8810b01bc05e8481003602140db839903ed021600e80630036003c19e863f070a4082031c0bd00de006c00e800f00ca02fc042819b0916018c272836b031a476c7f6834b1471021600d808500ca13bc79d801d001e2c5498a83ff09ca476c04c4085891212342418b15262a045c00e84e50e1a006c009800f09de4a1c23782750f1645948e58084817f006c0328442817b01bc00e84db017a006c0038fc902160074072838e817b01bc00e801b09b62d3c20381b681670bac1308088815b1b0c43081eb104207e45a9810f0262307a045cb530116098a053ce6b0c69028e9d082a9049d01f600e8bf680df01bc03dc01b003a18fa03cc3d9223901be00d800f02ed01ae7f3912d0ada4492021cd911e9a10747a8401d803a006c007840300dd006e46c801b28b639542ac800f0dae006c02884ef09e6584402183370366019c427870d059a18e494f85f1086a17f4035947700ca0e3416f8fd52a324384836813110b5010e0078719036500a670e856d1c51006e2ac8051001e0e6c3f9400f808625642778029001e516c00d804d014d010e007945b0052006c0218029001e1b7c27785c700da516c03c8ee1015a01ec03e82510cb101e636f84ef0086171c036800f28b600a410080ac8087028c27780430052003c2ac805128b60f4c026820300f2006c053c117014e02b608b804d00860f5460583e32511029e3ae942c80f30b7c085807900fa000c23380a70cba02b2053c70311a62d4c44b81c70079028e007945b0ab21b7c38c95f5014610fc72b40a38086003c2ac8719040600a4053811728b61b7cafa860b009a0f4c028810b09de02cc48c82df0146239443d80ad8bc650d444a40a387ca54c414f400f801e05b2043c263260e2d4a007c087001e1fcc014811702321b7c02184ef1dce028c48d809906261102051c00f0fe61b7c02184ef02f20d2c393863f20f102661a582030e4e18fc7bf400f8052021c08b8043001e0bac1e9809302320f041ea4087808600a4007801b162a0e3c27782a9010e52dc0444093871e000c48782c31ff20afa043c10b023a09ec186820b2af64e840848149034e11849a384512539003e00780290026006c58a400f8086004c9db838f00520bac049801b15be02641b08a590c6a003c1b98cff010e11dc906409985e239aa049c013066100a646c8fc900860bac1c786df09de535428d82490a120f4c049811d04b20a9413184770132028c10587051ff20364056881d107600a41428f3b18f254c413385c7153902b64148b0512960a141b08c791b51026608e827b0602307c46d881e81270224277851b07a60e3ca6a824903f24ba441887bb05fa1a84a5b409183ce04541024073890e2262009c09100ee003c009806f951e18dc00fc33d0705004e0098077001e01cc334801f0386054446e80a301be1154145809304060d2c19e806f1d120e941aa80ac80e701dc0518013001e0e3c10f821904e6091431183eb098e0d84201809880df0ec4b47820306961b8a009c089071e028c0fc806f0cd219940098703093e123c69c824907a61d8419c401386ce056400980bd21620d7c039864708ce0b54a5440bd86ce05641fe80c30d7a0be4233807d019502d64d392c4814701dc07740998c7e136c1a58203210d01ce1b3815900e2240c1b3815901860ff49e2818680df1034048401382b2004a00fc07706ce0ff446e801f0176061c27588ed00e601bc359826a80df11540378023022e1004222406f8eba009c22083c500dd01ce46e86bb28ee01bc1f483e51f0d007e03b8367002623740c484eb00e6007c04c80930792269a04cc36707fa10c4051817105f20262039c36700ee) (ReplayFast.packedGroup 6 0x1c635409180e607d40188090812b01cc04a81f5012d0266136800e812f003c1d983630e360eec1da83810fba256416d81ee812b003c047806da4aa00c4003811f1df6390c036408f800e00c4039892d011e1a741154091800e24b2047c007006201cc442892c80ef038c0188073000e2e9a002c00f04da003c26d80770916139443e800503e60ec4018800717c6254c0b08797011d0016007803109b601dc43e8481091633ec27280c7095a12bc0f280051d4a023e018800717c6254c0918209117e09bc4c24077801e136c018871b00ee03a427180c70122023c1dd409186d21eba047c00f09b621f47524077801e00c400380510a5a0532036c05d1b15015e26394968063003c1b5871b077600c402b82e5000e558202bc00f011e07c438d806d000e4b94305805106d60eec048803109b60ed415b816b072e14942968095275601ec93b96a500ae0e8c03b40578af6015c26d8cd5189607f402e82af1b8206743bc4091811e01b4081408f801e1c6c1b583b507760adc8e2800f00da00c41b5871b077602ac007800707de01cc028855d0a4a023c529805d0122271ca1d4095801e0144049c52d1d8100c600782b3001e1c6c003808b25ca182c1dc805106d615f404483b507760adc1b7807324e60b849328ea51b4a00c40a3810b1fda17d45e9852d0a4a271c7a1841300ed02461f7906f1ba60174529408f840641bc80b90e9072a43b2046c25d10b1022e184800e8113003c38d82c8810f11f4444403f8cba0334283803e810b21f40074073801e01442ae82b316a611dc50f800f00a20acc02e8073000e14fc5ac8b45019a197403ec4231ffa1fa2039c00f056601ca03dc007293101de007923916d21be4094407580ba11cc7154073849211cc50d406f82960c3a035c00f000e1c6c212829900da01bc035847302c501ae0078299000e047c9dd806b00dd01c602e84731b2901be007800700a2500c9dd806d023e21a429f83d100de0bbc038897112ca4ae4066897680e31c1400389cf00e2280c3ad80f280e3003c00380510a7e06f47798d81082e106c7748eed09b61484292848104ea46a40a28b4480df003c00383d1023e21a4028853f17a625a451b8a0f037a06d47798d81082e2fea036c2b3001d01ae87282031ca2401a032d0871bae105c83f402980ca01ac036806f082e00a46da406fa22615b47ee406d8836104413c406b80d6106c2088e1880d738a420b911a80cb125c2e5841300d5011e0ac9594805b003c30594b908e5006e03a8bf8802b034c7d0400f800e003a009c07104e9003e0448013001e0902009c01307be0aac9d040138026006c03b8015005a0f7c039402d8026044c08640138026006c0f8807707be4e845e9839d0552151418a401b801e03bc139832504810056089820480270054044801305ae0f7c9d08064802b004c04486c707be006c221801505521c243dd8046803707a42218013026602241ef80150552084400d81150d8e218440387090f762274abf86a7041a142c1c7401b81121b1c1ef801505521c243dd8211022a2184403866b113a0c549ee802d0d4e14fc1e9838f019a2764269801a805b1eec08a8015002600b401c8374807f11d4066803e80270f7c108806d01de004c1208089064a09ca036c015048211740444065801e0a52031c3d30035011e4238091060500b601680f2807f0924566403386d609da018c36b184d009e2d981d515f5005603b802705e23e8c00a8e3f006203e40258032806300542c5825b06ca009ca198e3f03d217941788fa327b219ac1c7807700620c6469092c506fe0a0403685cd2446059c1a4846102dd00c600a858b04b60d94013943326a6022476080151c7e07a42c5802705e23e8c1b2825b27b21794335838f00ee03fc19395e70066013c53e801b05e60a0c2e68637151e351424f4015804e0bc47d1825b06ca50cc9ec85e50cd6237403b8031002a0234af38389043a412c23186b904e900c603b802700620bc47d1825b06ca50cc33588dd0066041c07f80a915c63932019c2f11f46096c1b2943327b219ac46e875d064639341bf80a88063009c1788fa304b60d94a19866b11ba01dc01880150046057c01980a1017602d2019c66b11ba009c2f2825b012a0e2422d84b90ca900c612d807706ca00cc01889d51e6d00ce178825b0bca0c6433582830eba011c22c402780c600fca76807704b619ac46e838f06ca00cc4a28bc303d2011c01889d528ee009c7d183ed02be0d8438183f88067018c03b8033071e480404486910266084410c81bf0489018e01f94ed1e42162a01fc0770066096c1b2834d0b9e1eac1ae8649007e38fc2c580970cea4d4c19d403f84b61eac17b82f90b9e0d3425a836506ba19ac46e803f00c60574032809b048501960508019134d018e12d87ab05f2173c1a684b506ca0d74335840f2bce458c2308bc2807f096c3d582f906ca0d74037834c8067096c33588dd06ca00fc35d82f90cae018c1ae8065006601be05b808d2bce1194a3b406585ee1af41a48e3e80c7096c01f86bb138a1874335865729da46fc207803324a6162a019c66b00660b7201fc25b0cd60d941c98e252a4e02e48f882c51786162c32a803388be027a007c013001d007e160844902b2054a00ec46108cd006e2308490801f003c0448273145e0e3a007c2ab000f)))) (q (q (ReplayFast.packedGroup 6 0xc6c05d82b500f6089205dd0d702723e3a054c00f01121be405440a3851a09da027c00900da08bc00780890df2001c051402f809e02ec0178305013d02ee00780070012157c051cd47014500be11980d7005e041479440a3a10a05047f9404f800e013a037c00520a2315482181391ed5013e027806f014601b2054d0ab02823ffa051c00f011208fc11c908720ae1be43199085044e0c6c09c8f7a80df5264004404f9a8e0022024c00f0de21bd491d82cd03b202a433340358abe1132004c00f006a00240248d908013002421b80348093028c50c4043800a0b4c4fd4041800a3b1a01ac00f000a3d44004808900da00d47918f452b563bb441a92531a420b7c31189bb20ba45bc8e9927905ca01ba01ac235047e08ec7898d91029e3c0a004c005008200d47a892331b22002405d800703323c0c03682391a423c8a004c007000a00d47a885fd1e2617a402092331b2209447a983c11996333c1fa942907de01247818469001208bc75d8f5b1e461e1c16f874104ca20e2020c00f006a3d4450c8f3d082a3644033800f00863c8c01a8f5114323cf420a8d9103563c4c0208f03045a01b2021c00f1e7a00d47a88a19082a013a01ac0351e46010c79e8417009f25746c840438c1600d47918d6f008614b41f340358182001401a8f03017a3cf402783c10006182c04492690bfe390c0218521065e0cda05ec4171c86364201ac00f000a182c11d80351e7a105c6c88eed2b7a41440ee8e9e806b08ec0609269017e18140248f130012073c01a80bc818319fc7a940bf8782001c1fa40bd838a102201ac03504e21e1c3bf824903fd02ee0078a19082a419479e40b5800a0cda059c03313ad02b601e8b3e8157003c2af805c81530f1c8a88202814f029c856823d0476378c8c58c72814f08c4117822d1c56462c86c40a3828204fc77640a1ab7a003a04fc005066e022204dc033131d025600290010285024616483ee811f102c00393aa8113022480d408b88f204c463240898116380c0a0808916d1022e80d808b21ea04dc09e8f991e5e03dc00395cc8117003c2af901b12363cbc09e812f011314b487a4085838e371a03ac05d005a3822039c005050e107a036c073000a294450f801d150e021408a81c100ea2a3432e806d0ff204949d0946114d60f4c0a38a3f270a19b403f8499000a3e8c2c586bb0b5101d650f808500ea2a32042c97b010a00745438a1f031e2a32042c0050e06403c160815902a6158c03bc00504061f7414382df1a09007e00282030fba0a1c16f9068803b2a3400e8a6b010a1c0c8078a1f003e01da042c00f003a29ac54686630e32287c03b800d0fba02141ec848e810b003c38c8a8d003a29ac50f8077001a1f74a7383f9152101e62ae800e803b2a3400e8a1e80ef25ec039806d8cc60f743fc401d800a003c0038a770226294400e811f12f606ec03b8a870a8a3b947778cbd00da1be413484bd1de6196c2ec8f4e80ef003c0038a77003a25ec089871900ea19b4151929b147d007632e801d001e1c641dc8a3f000e117453b401d950e001c53b82690e06403c1608159003901d60028a510406282c210828705be34140b94073800e29da036c17514ed01ae63280cd18ca2d4c0ab84792571018e02e816480c3001c6328b5319020334124874d2c950056239865f00290146007805d00e2362c37c8d92806731ac0198c6500a21c0c17d4051854e003a01cc039088d00fe01c83f68067001432e8bf9038229dc01e92d10c46210c381869d0fb612f42638829188a4d8c3348062806300145fc8b45031629da002c00f00c200c40198007056601440028e4506d20224336811f125a00fa028c00f00620acc03981f5000b003c01884730066001c0458c6508ee001402886f900ba01ac84381b11bb501ae007803108e600cc003808b18ca11dc002833500a21be46a392231c8601d42728f9680c3003c0188033000e022c632800500a21be40398061187e07d431182b308ee136c03a8e43210d018600782b3001e00c403086230066001c0458c65098e014400286f909b60fbc03c40618066025a018c00f0066001c0458a7100c20acc0184061801e001c03583d1006629c432e80730e360ee40448a3700c22262035c00f0566003c0198007000a022c6328a710cba01cc9d08a3700a21be429f871b08ee00c412483b9023e25c466b812c80c301cc0038214806701cc0198113001e1a8434f8073271e0142019c07302260184045806d001e196c02880050df21c6c0198ad5217e3f0c035406d801e196c9dd4061801e014429f831500e500fe007800500a21be439980708063003c00280510df2001c26d83ef0746294c124911c800b003c002871b07f500160079255000e01b40308005007e29da002c00f006201cc036808f24aa001403b806110e6182c003811f1e5e034c04a80cd01224c1c4b1808512dd02560079255011e001403680770062001c08f8f2f01a6018452f80850062001c08f80730406506c77d4091801e01cc028853f019a143451f408f801e01840369255006201cc028853f000e0ecc4bd8a771462033460e4061801e01b4030826d15010186018806d12ee001c5388073022a00c4003806080db023c007806d001e495404a80050122026c23b826d001e072442d409b801e21cc01880510a7e001c08f8a18812f) (ReplayFast.packedGroup 6 0x26401284db011201242bd930126da56fc06a804a804b01b40138045009e08a411380c7004a102a027c01d009e0b2404e866d009a414c52290e6809f02f431c95068097022423b813d21810126069802908ee2dd46244045803a01142258638808b4774013804520ba04e2022d2070039009e00380270087042400e40419e6201047724037823e0f440988ee4804f0264013402f819a19741ab4027803a009c0ab8477011206c40a64027803a047c772813b000a033479587ef0299008e0738a0705a202ea00ec06d004e00bc00e80070252182c0118b5b18da32240fa8a2f0a0a592a011c099000e01142a28b45016231aa00ec027003a02242178128803b009c011802f025e43f469f80bd04ca01b425e867d0cf643ec003811701321c3400e857b055e00dc1078045086e10a4263952d1c0a07a413e828921723aa477e8439188a15d459c403796b622146444027804602640308de50025008e036802701e6043405f809f0e1a040c0308007006e0b4c23b805901c2022406684750c06008c8754037804e043405f80f3013e040c003806100da431c69484750085009e0a2860b004e2d6c027806d19120b4c32e8d291209009e0a2863900da009c2bd8437085e55240448099008a16b41bc4027a4b2043c387870d004e00da022cb530162320201bc2030fba01ca017c0bf021900ae53182d301bd00a61d184db0111008eaa4819f205500763879259003e025441f802680370f5c1df8c64802711dc04440098d8a1b1c04d4001800200247c38089016a000400d80a90026002448d8521003a351c011401d86220df200dc06d0012000448d801d0035004e01580890002052c0098639020d004e0048001000e3e1c04480090002246c05485250026148420580c70596001c062852d20f6052c05a811f006e1aec19980d703b600a407c802e806f022448d8013000e102c06382cb02960ae4017d21300470194053806c802741ec48d802300320f341e083cb016a0484047847f002603142378028803b01e40008009006e00bc00e4037800e040c9d595450b7900be0038f8717ba040c6a380f3020e182c48d85fd006e00bc6f18dd7045a37dc05e811f06da046a021c1ad18d500be20a8e8b005d00de70a81cb214900ae03680010012001c04481050086246c2398e2b225610547c3911c803701740458e268003000403640038e1e04aa000c00700020024001811f23ba0d9c61c40038002006c0048003008a378c1a18089005637dc1168dd7009648ec522922324ba080c024935706ee07340eb8e1502d605fc6f780371af101160008009011202f46a380b5034a047a000c01b0012000c03d8d471bae029c05f80891a8e375c9d5811f014e04146f1822d1bee02f41648c2b1c2a00ec13281470286057c0e7816b016a0c148b181351c5a383c02282af1af2371c067819501061d0c39f920b000219c410d407b8036002404480b523d603fcae680f701f6048c199402f8112421c05490848037002400d91eb0172001cae6949901fa03ec1be8224803700240018007005e006c05f80f3056a478c03d82bb023a1c3438780bd02920a6a03dc01b0232478c6eb811f010a022418880bf00f61134021800c810b216c042813280370ad4a4c8224800b001400d40eb800a250a007c0eb001d05ce00283ce81cf0014073417183c2003a0b7c005049505b61a3800e82cf05ec0074163800a3fd20b0c0051789057e00292aa82bb078c00741599736003a0aac005060d054e002828682a3001453e414b800a3d120a4c005252d051e0028d20828b213c0074143800a494a005c00b001d04fe0028720827b00141b8413b800a26ea09cd2e5001d04de441800e826b00149204133800a27ea098c00520a104be00295c6825b574c0074129a972003a092d5ab001d048e002953a823b003c00294ee82374e940074119a9ce003a08bc8c3001d043e941800e821b1e5400741098abe003a083c6fb001d041637a800e82071c6400740ff8db2003a07ac6d7001d03ce36a800e81df159400740e5800a26f2071c005149503860028bf881bf00145f440d9800a2fb206bc0050721032e002838a8193001450840c3800a2c6a060c005164102fe319800e817b001416f40bb800a2932054c6f9001d027e37f800e80df001454c4059800a303a027c00518250136379800e80871bdc0074035800a2e82017c00f23c6375c6fb823b1c5618cc02191e324b20a4c90e8183023d00ae7158de3046a37da001c00900b2013c01a80030056001400780891e8a351c166856517a21132015c0a720ae08dc8434003801e002402780350006027c2af800f000a1b64ad58059089a1bec02683c12556494c69082df0e1e01bca988007174a03dc07c8333031223a49204003813e003c01780352122013c86c82370006002404486d92b5602ec0158317015102ee0029051201900ae84890cf055a0c140b580bd1a5a3a7405d802b0e6e1ce48f087412696084c0419067039a437205ec00f008a40342b2814121ad011600780450db24eaca539531179d02ee6968e9d00562ec201ac02f011200d404f831b01533e3c09a900c806b00140448337009e01640048089062202a403d800f00b2013c01a40a9801e0ad418e822517a252642b2844c80f72f441be404f801e00bc00480890df218cc027809f0152)) (q (ReplayFast.packedGroup 6 0x7040404013800e004c0668b448027001c32e8b450002006c00c860b00ba11e400981dd0122385a009c007168a047c1108cd31599003e23e808726d6014a002c0bf0001000e16980c08003001c0018001022603840508157038e005a001c01301422d4c00181c70181000e0038b45000600140604003800e0284362801d00060dbc00082f106ce0d64023870300da030412d8aa30cc2003a00ec00704420002002c06d161e1c1401e8b588007001c00080a116a6000c04d815507a204442a280eb05a600ac23b810924ae05ca001c0010142000c0038aa3168a030403686610d8a01dc0074003800e00040508b5302160db45a280c100da1514169802b098e441459c4001805e2d64001806d0c4600bc06081c705a60002001c0070006007401b802f01ea2d4c5ad8b450206049423c80a503222ce2001c06d005e00dc00e8005000604645a981c705a600043118b588003001c0098037003a0d940178ef32022047c0a880011012131c59c4005800e03cc021806d00ba11cc012800500763d0448d8e1a8077001c0464005800e11cc02e83650cda1ccc03880050562047a00ec02f01ea00ec0928003007e042400e403f800e2d4c0e38545142a2f1c056401d805e03d401d812516a6000c0e39049003a1b140368b0f05a61c14020401d800e28543118b3e8007001c01780f5024a2d4c00980e10192151401f80450212041c7ab80031a8e556c00e80ec808b032431180c2807f001c5a980e10a8a047c0aa81091ddd00ee01780c101ea010c01f806d00ba11cc01d891b1b95010e003853f0116040c083403f805e071c0508b52806f001c0178b59168a00dc01f8007005e036c32e8b530a8a2a8c06082d12916071c3ed89d128d100de0508007017a00bc5a9808b08ee00040dc8037038e00448088cef19e201063419468806f01bc06482cf006d00fe07a812480770b4c239805112ba3c9a01bc05d08e6059a013c26902d2009a017c02f0142001c03682d3145e3204a4587db18d605a4018c545190100be0368a2f00b100b618a869f0d424aea015c1c7073e3d2a014c4371ba100967c392331b2900160b6800480430574002401d8636001200dc105000900660548004802f00c46354013816a0012008c2d105a627d2004c1030066047c0048011017a06ec65e9469002600fc409401383760e843ed876f02fa01fc3d981031c6605a4181853f08f207a44378e3f0ae5004608f81bb1dc5003e91f8156800b0264002400b8066276a002c00f0022002c00e800501de02fc08f8037008200b47384005801e004400e853f0026182c003811f006e0084028805d0cba055c6e0847700320012009c00f002201d40038036801f012c021801700260044005800f01fe0cb417a8329003a07f4760896d1e8617f4a8f8417082219fc044816f1be5005e0098017001e2d7c00e40178c0a002a009c01d0212002c00e80130202139406b8521001e173423f4013801e002c00e801302e21c3c00b801b0a5a504ca0a82f502b6058400394a880370c841be401380260044049801c8027002c0088013002f148400e4013803a17c42fe804d0112003c07f82cd07b6004c16483a300923f52009c4770089004600580170052007400891c70fde01a448d80b70309004601491c7003a00947e587ef0362246c044885d00223cac78e801b002600aa012c025001d00a6007801d01de02fc012c00302e1005e00e8109002d008608f8028802f002c00b80e909c6115426d4019819a01f200bc089000e047c23b8b5318ca055c01780248017003c00e80070212002c00b92292326053c074864b156a0224ae6847702ae313200bc05b001e005c6c5801d02120c14296852520f636847038e0100aa03c40d0812709461d6400c8de5020230246f98dc1015e382a00cc05b003a0424292804e802f003c00580070042484a008c15709b6005c044811300ad002e02d801d0a4a14842968109001e2b8c23f80610016456c0078305011e102c00c83bd00ce37fc6d08e071b1600ec02a81a101e2049c3ab8011039e07442bd92591bd501866e9800b1cc1016e03680ab0039013e4e380608017003c06381630015003e007804b8a5a0072014c13b19ed009e40e948b0d0e3d2a012c13b1dc9005e26d94790111003e00e8109013200a45a9800f14520ba40278a80801f02640148027001e00743f791dd12ba01a47218067123602e405b8017030a088c0ab9332801f003c0128027003a012c05e8049084e4bb2024c0bd06da0994044801d00ba012403a8ec11b4237043b38055032603746ff85fd0bee15ec0fe84a1055e0af439f805b014635d2025c00f01120264014802700960a7402e8df301a600aa027c00700d5012e101885b052d003e04c8029004a03cc013801d09b6379427281b1008a19b404e899d16162eb400784f505210116101885b0dc500a604c801d008a010c01482d308ee02246f281b100ba37ca009c4db002500a604c804308ee022408084e51bca00a40228027003a06c40e38dc120120b44025804d07720b2406589f905da27da025c01d03623b04a8f84171fda3e52001d1dd00064172022c045000e0382022c01d021214040224049803a1c3c0268ce300e901160138099003a11dc04481b109b6011402680752a3e092407140459d820b246a381330dc5009600e8109004e) (q (ReplayFast.packedGroup 4 0x3c0008019001a000c03685c5097a002c0fa80010c160334a2e400f8002182c001800d00da07d4007800718ca11dc0e9400f819a592a006c06d000e004c00080590cba003c0708009000607d400880cd017e005c1dc8035001a02f4101802301a204da00bc007000201640708011019a02fc004800301ca04545174011800e016432e80010c16000c0fa85e710621eeca4780e0801f001c02c80010c16038400780cd00065934036400f800e000430580e10012000c05f806d03460362004c01100b2001c0018011001231ac64081130a8a00b40b487070fb6009a004c009001e004409689ee8013001c03682d302d6000400c8033000604540088009006205ca007c01115de001c0a980bd000201b400885e9000607b41018c6b001e01640898303026e1ecc01487db02820e82009c01b0001004600180b100d9000e001806c801f18e4000400396b20004001800f017e01dc3ee83f916b5003e00980cd0182000c00880010032182c00f87dd15460fc420c800e8027001c5a240038006000400980bf01822d6c4a5883110521f8c41d842d0cde46bc1b785cf14122c3a001c0070002006c5a283dd1672007400980bf16b6172432e80030c16005c784899903d204fa00ec705014a2c3a00bc65d0002006c00c860b0d860304838803d097a) (ReplayFast.packedGroup 3 0xb000a0024001800d1912003c00080070cba00b2000c003001a3224007800100321974036801f03ea004410b8c56801b3224009806d0006003402f87db02824b42009c0130212002a009c00d001601b400b800300120594644400b8016004c03b400b8016006c089800280170074036800b000600343638015069e2bbc0088c52803b000c442806c8037000c006806d00c6025a009c0130071005e0098158800f001c659401180260b22007c00718d9002e0038001001601b400c800f125a047c0b9802100a1003e003800b08f202ca005c013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34307 : (runProg 6 (evenMask 217) (s34307,get4 s34307 0) p34307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h99 h107 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34307 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7419 u80 80),(R u1 Z4 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5065 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5630,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2655 99),(R Z6842 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z267,Z4079,Z7553,Z267⟩,⟨Z1105,(R (R Z5172 u84 84) u114 114),Z1105,Z1105⟩,⟨Z1951,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1951,Z1951⟩,⟨(R u56 Z2888 56),(R Z6938 u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4392,(R Z7768 u28 28),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),(R Z5327 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨Z3121,Z7089,Z3121,Z3121⟩⟩,⟨⟨Z684,(R Z4931 u114 114),Z684,Z684⟩,⟨Z1582,(R (R Z5472 u63 63) u127 127),Z1582,Z1582⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6733 u80 80),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3491,Z7215,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7451 u28 28) u80 80),(R u65 Z31 65)⟩,⟨Z961,(R Z5088 u84 84),Z961,Z961⟩,⟨(R Z1841 u35 35),(R Z5666 u114 114),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u56 Z2678 56),Z6871,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z295,(R Z4164 u84 84),Z7599,Z295⟩,⟨(R u7 Z1132 7),(R Z5206 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2944 57),Z6990,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4492 u114 114),Z7815,(R (R Z490 u76 76) u90 90)⟩,⟨Z1378,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1378,Z1378⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6470,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3319,Z7122,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5516,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6754 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3530,Z7259,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7478 u80 80),(R u65 Z64 65)⟩,⟨(R Z992 u28 28),(R Z5115 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨(R u117 Z2746 117),(R Z6891 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4227,(R Z7688 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),Z5240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2036 56),Z6118,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7043 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z564 12),Z4623,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5377 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z6561 u28 28),Z2253,Z2253⟩,⟨Z3373,Z7150,Z3373,Z3373⟩⟩,⟨⟨Z774,(R (R Z4990 u63 63) u127 127),Z774,Z774⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5550 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2503 u80 80) u110 110),(R (R Z6783 u28 28) u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3579,(R Z7303 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3876,Z7508,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u117 Z1067 117),(R Z5140 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R Z5768 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6913,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R Z7737 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5276 u63 63) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),Z6226,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,(R Z7070 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z646,(R (R Z4732 u63 63) u127 127),Z646,Z646⟩,⟨(R Z1499 u125 125),Z5424,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2279,Z6694,Z2279,Z2279⟩,⟨Z3437,Z7184,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z853 65),Z5034,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1739,(R Z5592 u114 114),Z1739,Z1739⟩,⟨Z2582,Z6812,Z2582,Z2582⟩,⟨Z3618,Z7383,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R (R Z7434 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5071 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5636,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2661,(R Z6846 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z271,Z4092,Z7562,Z271⟩,⟨Z1114,(R (R Z5178 u84 84) u114 114),Z1114,Z1114⟩,⟨Z1962,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1962,Z1962⟩,⟨(R u56 Z2897 56),(R Z6949 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z436,Z4404,Z7784,Z436⟩,⟨(R Z1363 u28 28),(R Z5333 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u46 46),Z6370,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7096,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4938 u90 90),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1591,(R (R Z5493 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,⟨Z3501,Z7232,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3776,(R Z7457 u80 80),Z35⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5095 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1847 99),(R Z5681 u114 114),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2682,Z6875,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z302 7),(R Z4191 u90 90),Z7619,(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5212,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6030,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),(R Z6997 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4524,Z7838,(R u107 Z535 107)⟩,⟨Z1388,(R Z5356 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2222 107),(R Z6495 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3326,(R Z7128 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4969,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1639,Z5525,Z1639,Z1639⟩,⟨Z2461,Z6760,Z2461,Z2461⟩,⟨Z3545,Z7280,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7484 u80 80),(R u65 Z68 65)⟩,⟨Z1044,(R Z5120 u84 84),Z1044,Z1044⟩,⟨Z1863,Z5733,Z1863,Z1863⟩,⟨(R u117 Z2757 117),Z6896,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4248,(R Z7694 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 Z1189 56),(R (R Z5246 u63 63) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 Z2047 56),Z6146,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7049,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4647 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1470 u30 30),(R (R Z5391 u90 90) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u12 Z2257 12),Z6594,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,Z7161,Z3382,Z3382⟩⟩,⟨⟨Z778,(R Z4996 u114 114),Z778,Z778⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5564,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2509 57),(R Z6789 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7326,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3881,Z7518,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1079,(R Z5146 u84 84),Z1079,Z1079⟩,⟨Z1924,(R Z5777 u114 114),Z1924,Z1924⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6920,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4328,(R Z7743 u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),Z5296,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6286,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7074 u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z651,(R Z4907 u84 84),Z651,Z651⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2294 u76 76),Z6713,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3447,(R Z7196 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z864,(R (R Z5041 u63 63) u127 127),Z864,Z864⟩,⟨Z1751,Z5601,Z1751,Z1751⟩,⟨Z2613,Z6818,Z2613,Z2613⟩,⟨Z3653,Z7391,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7442 u80 80),(R u1 Z18 1)⟩,⟨Z926,(R (R Z5075 u84 84) u90 90),Z926,Z926⟩,⟨Z1830,Z5645,Z1830,Z1830⟩,⟨Z2669,Z6854,Z2669,Z2669⟩⟩,⟨⟨Z287,(R (R Z4119 u63 63) u127 127),Z7583,Z287⟩,⟨Z1121,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1121,Z1121⟩,⟨(R Z1971 u110 110),Z5947,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6969,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4427,Z7791,(R u12 Z453 12)⟩,⟨Z1369,(R Z5340 u90 90),Z1369,Z1369⟩,⟨Z2171,Z6398,Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z7101,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4944 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u127 127),(R (R Z5502 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6743,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3512,Z7244,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R Z7463 u80 80),(R u1 Z39 1)⟩,⟨Z974,(R (R (R Z5101 u63 63) u84 84) u127 127),Z974,Z974⟩,⟨(R u99 Z1851 99),(R (R Z5692 u63 63) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2686,Z6881,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z316 7),Z4200,(R Z7633 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6071,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2953 121),Z7007,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4559,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1392,(R Z5363 u90 90),Z1392,Z1392⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6518,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3337,(R Z7135 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z754 u80 80),Z4977,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1653 u80 80),Z5535,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6771,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3563,Z7288,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3862,Z7490,Z87⟩,⟨(R Z1049 u53 53),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,(R Z5741 u114 114),Z1893,Z1893⟩,⟨(R (R u117 Z2766 117) u125 125),Z6900,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4263 u90 90),Z7703,(R u7 Z337 7)⟩,⟨(R u56 Z1197 56),(R (R Z5257 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2061,Z6154,Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z7055,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z628,(R (R Z4671 u63 63) u127 127),Z628,Z628⟩,⟨Z1484,(R Z5401 u90 90),Z1484,Z1484⟩,⟨(R u12 Z2261 12),Z6614,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,Z7165,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5011 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5570,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6795,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3609,Z7347,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R Z7525 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R Z5151 u84 84) u114 114),Z1088,Z1088⟩,⟨Z1931,(R Z5817 u114 114),Z1931,Z1931⟩,⟨(R u56 Z2831 56),Z6928,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4348 u114 114),(R Z7754 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z6307 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3106,(R Z7079 u80 80),Z3106,Z3106⟩⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨Z1554,(R (R Z5453 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2316 u46 46),Z6719,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3454,Z7202,Z3454,Z3454⟩⟩,⟨⟨Z877,(R (R Z5050 u63 63) u127 127),Z877,Z877⟩,⟨Z1760,Z5609,Z1760,Z1760⟩,⟨(R u99 Z2642 99),Z6825,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3670,(R Z7405 u80 80),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7447 u28 28) u80 80),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5081 u84 84) u90 90),Z942,Z942⟩,⟨Z1836,Z5656,Z1836,Z1836⟩,⟨(R u56 Z2673 56),Z6860,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z291,(R Z4136 u84 84),(R Z7592 u28 28),Z291⟩,⟨Z1126,(R Z5195 u90 90),Z1126,Z1126⟩,⟨(R Z1976 u110 110),Z5978,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2940 57),(R Z6982 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,Z4476,Z7808,Z484⟩,⟨Z1374,(R Z5345 u90 90),Z1374,Z1374⟩,⟨Z2186,Z6442,Z2186,Z2186⟩,⟨(R u126 Z3302 126),Z7112,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5511,Z1614,Z1614⟩,⟨Z2431,Z6750,Z2431,Z2431⟩,⟨Z3521,(R Z7252 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R Z7474 u80 80),(R u1 Z43 1)⟩,⟨Z982,(R Z5108 u84 84),Z982,Z982⟩,⟨Z1855,(R (R Z5701 u63 63) u127 127),Z1855,Z1855⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6887,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R Z7648 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5234 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6094,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2961 121),Z7037,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4567 u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2234 107),(R Z6535 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3352,Z7143,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z769 12),Z4984,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R Z1657 u80 80),Z5543,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2488,Z6777,Z2488,Z2488⟩,⟨Z3569,(R (R Z7297 u28 28) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7497,Z141⟩,⟨(R u117 Z1056 117),(R Z5133 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,(R (R Z5752 u63 63) u127 127),Z1899,Z1899⟩,⟨(R (R u117 Z2771 117) u125 125),Z6905,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4276 u90 90),Z7725,(R u7 Z341 7)⟩,⟨Z1210,Z5266,Z1210,Z1210⟩,⟨Z2074,Z6166,Z2074,Z2074⟩,⟨(R u121 Z3048 121),Z7062,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,(R (R (R Z4692 u63 63) u114 114) u127 127),Z635,Z635⟩,⟨(R Z1495 u125 125),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2271 107),Z6675,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3425,Z7169,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R Z5580 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2573,Z6802,Z2573,Z2573⟩,⟨Z3614,(R Z7358 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4064,(R Z7529 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5165 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1945 u46 46),(R (R Z5831 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6933 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4375,(R Z7761 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5317 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6326 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3117,Z7084,Z3117,Z3117⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4919 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5459,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2334,Z6726,Z2334,Z2334⟩,⟨Z3469,Z7209,Z3469,Z3469⟩⟩,⟨⟨Z882,(R Z5059 u84 84),Z882,Z882⟩,⟨(R Z1764 u114 114),(R (R Z5616 u63 63) u127 127),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2646,Z6835,Z2646,Z2646⟩,⟨Z3679,(R Z7412 u80 80),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7421 u80 80),(R u1 Z5 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5066 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R (R Z5631 u63 63) u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u99 Z2656 99),(R Z6843 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z268,Z4080,Z7555,Z268⟩,⟨Z1108,(R Z5173 u84 84),Z1108,Z1108⟩,⟨Z1953,(R (R Z5846 u63 63) u127 127),Z1953,Z1953⟩,⟨(R u56 Z2890 56),(R Z6940 u80 80),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4396,Z7770,(R u65 Z428 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5328 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7090,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z695,Z4935,Z695,Z695⟩,⟨Z1584,(R (R Z5487 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R Z2345 u110 110) u125 125),Z6734,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3495,(R Z7217 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7452 u28 28) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5091 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1844,Z5670,Z1844,Z1844⟩,⟨(R u56 Z2679 56),Z6872,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨Z296,(R (R Z4168 u84 84) u114 114),Z7603,Z296⟩,⟨(R u7 Z1135 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z6010,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4512 u63 63) u127 127),Z7833,(R Z491 u90 90)⟩,⟨Z1379,(R Z5352 u90 90),Z1379,Z1379⟩,⟨(R u107 Z2219 107),Z6471,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3321,Z7123,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4965 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,Z5519,Z1633,Z1633⟩,⟨(R Z2451 u127 127),Z6756,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3531,Z7266,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R Z7479 u80 80),(R u65 Z65 65)⟩,⟨(R Z994 u28 28),(R Z5116 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1860,Z5715,Z1860,Z1860⟩,⟨(R u117 Z2751 117),Z6892,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4228,(R Z7691 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5241 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7044,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4624,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1447,(R Z5380 u90 90),Z1447,Z1447⟩,⟨Z2254,(R Z6562 u28 28),Z2254,Z2254⟩,⟨Z3375,Z7158,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z775 12),Z4992,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6785 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3589,(R Z7310 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3877,(R Z7512 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨Z1070,(R Z5141 u84 84),Z1070,Z1070⟩,⟨(R u117 Z1911 117),Z5772,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2789 62),(R Z6917 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R Z7739 u28 28),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5290,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z6247,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3092 u64 64),(R Z7071 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z647,(R Z4904 u84 84),Z647,Z647⟩,⟨(R u126 Z1530 126),(R Z5425 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2280,Z6698,Z2280,Z2280⟩,⟨Z3439,(R Z7188 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5035 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1740,Z5596,Z1740,Z1740⟩,⟨Z2584,Z6813,Z2584,Z2584⟩,⟨Z3619,Z7384,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7438 u80 80),(R u1 Z13 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5637 u63 63) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2666,(R Z6847 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z284,Z4095,Z7572,Z284⟩,⟨Z1116,(R (R Z5181 u84 84) u114 114),Z1116,Z1116⟩,⟨Z1963,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1963,Z1963⟩,⟨(R (R u56 Z2899 56) u64 64),Z6953,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z440,Z4416,Z7785,Z440⟩,⟨(R Z1364 u28 28),(R (R Z5334 u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2161 u46 46),Z6382,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3200 126),(R Z7097 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4939 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1600,(R Z5494 u114 114),Z1600,Z1600⟩,⟨Z2403,(R Z6738 u28 28),Z2403,Z2403⟩,⟨Z3503,(R Z7238 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R Z7458 u80 80),(R u1 Z36 1)⟩,⟨(R Z969 u67 67),(R (R Z5096 u84 84) u114 114),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1848 99),(R (R Z5686 u63 63) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 Z2683 56),Z6876,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4192 u90 90),Z7623,(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5215,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6046,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2949 121),(R Z6998 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4528,Z7844,(R u107 Z538 107)⟩,⟨Z1389,(R (R Z5357 u90 90) u114 114),Z1389,Z1389⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6502,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3331,(R Z7129 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z748 71),Z4971,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,(R Z5526 u114 114),Z1641,Z1641⟩,⟨Z2463,Z6762,Z2463,Z2463⟩,⟨Z3546,Z7281,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7485 u80 80),(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),(R (R Z5121 u84 84) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1864,Z5736,Z1864,Z1864⟩,⟨(R u117 Z2758 117),Z6897,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z334,(R (R Z4251 u63 63) u127 127),(R Z7695 u28 28),Z334⟩,⟨(R u56 Z1191 56),Z5247,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2052,Z6149,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7051,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4648 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1472 u30 30),(R Z5395 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u12 Z2258 12),Z6595,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,Z7162,Z3384,Z3384⟩⟩,⟨⟨Z782,Z5000,Z782,Z782⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5565 u63 63) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2515 57),(R Z6791 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3595,(R Z7333 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4049 u84 84),Z7520,(R (R Z193 u76 76) u84 84)⟩,⟨Z1082,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1082,Z1082⟩,⟨Z1925,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1925,Z1925⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6922 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4332,(R Z7744 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5297 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R Z6294 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3102,(R Z7076 u80 80),Z3102,Z3102⟩⟩,⟨⟨Z652,(R Z4908 u84 84),Z652,Z652⟩,⟨(R u126 Z1542 126),Z5432,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨Z3449,(R Z7197 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z873,(R Z5042 u114 114),Z873,Z873⟩,⟨Z1753,(R Z5602 u114 114),Z1753,Z1753⟩,⟨Z2620,(R Z6819 u28 28),Z2620,Z2620⟩,⟨Z3656,(R Z7398 u80 80),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R Z7443 u80 80),(R u65 Z20 65)⟩,⟨Z938,(R (R Z5077 u84 84) u90 90),Z938,Z938⟩,⟨Z1831,(R (R Z5646 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2670,Z6857,Z2670,Z2670⟩⟩,⟨⟨Z288,(R Z4123 u84 84),Z7584,Z288⟩,⟨Z1123,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1123,Z1123⟩,⟨(R Z1972 u110 110),Z5959,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6972 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),Z4431,Z7803,(R u12 Z456 12)⟩,⟨Z1370,(R Z5341 u90 90),Z1370,Z1370⟩,⟨Z2177,Z6402,Z2177,Z2177⟩,⟨(R u126 Z3206 126),Z7102,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4945 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),(R (R Z5508 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6744,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3515,(R Z7248 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R Z7464 u80 80),(R u1 Z40 1)⟩,⟨Z976,(R Z5102 u84 84),Z976,Z976⟩,⟨(R u99 Z1852 99),(R Z5696 u114 114),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2700,Z6884,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z317 7),Z4208,Z7637,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6079,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),Z7022,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4560,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1393,(R (R Z5367 u90 90) u114 114),Z1393,Z1393⟩,⟨(R u107 Z2228 107),Z6526,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3339,(R Z7136 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z762,(R (R Z4978 u63 63) u127 127),Z762,Z762⟩,⟨Z1654,(R Z5536 u114 114),Z1654,Z1654⟩,⟨(R (R Z2478 u46 46) u64 64),Z6773,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3564,(R Z7293 u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1051,(R Z5127 u84 84),Z1051,Z1051⟩,⟨(R Z1894 u53 53),(R (R (R Z5742 u63 63) u114 114) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6901,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4264 u90 90),Z7719,(R u7 Z338 7)⟩,⟨(R u56 Z1200 56),Z5261,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2067,Z6155,Z2067,Z2067⟩,⟨(R u57 Z3033 57),Z7056,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z629,(R Z4676 u114 114),Z629,Z629⟩,⟨Z1485,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1485,Z1485⟩,⟨(R u12 Z2262 12),Z6622,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,Z7166,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z823 1),Z5013,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5571 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6796 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3610,Z7348,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R Z7526 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R Z5152 u84 84),Z1095,Z1095⟩,⟨Z1934,Z5821,Z1934,Z1934⟩,⟨(R (R Z2851 u53 53) u63 63),Z6930,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4367 u63 63) u127 127),(R Z7755 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3114,(R Z7080 u80 80),Z3114,Z3114⟩⟩,⟨⟨Z663,(R Z4913 u84 84),Z663,Z663⟩,⟨Z1558,Z5454,Z1558,Z1558⟩,⟨(R Z2318 u46 46),Z6720,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3455,Z7203,Z3455,Z3455⟩⟩,⟨⟨Z878,(R (R Z5056 u63 63) u127 127),Z878,Z878⟩,⟨(R Z1761 u114 114),Z5610,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2643,(R Z6829 u28 28),Z2643,Z2643⟩,⟨Z3674,(R Z7406 u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3757,(R (R Z7448 u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z943,(R (R (R Z5082 u84 84) u90 90) u114 114),Z943,Z943⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨Z2675,Z6861,Z2675,Z2675⟩⟩,⟨⟨Z292,(R Z4152 u84 84),(R Z7593 u28 28),Z292⟩,⟨Z1127,(R Z5198 u90 90),Z1127,Z1127⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6986,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4484,Z7809,(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5346 u90 90) u114 114),Z1375,Z1375⟩,⟨(R Z2187 u110 110),Z6446,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3303 126),Z7114,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4953,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6751,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3522,(R Z7253 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7475 u80 80),(R u1 Z45 1)⟩,⟨Z983,(R (R Z5109 u84 84) u114 114),Z983,Z983⟩,⟨Z1856,(R (R Z5707 u63 63) u127 127),Z1856,Z1856⟩,⟨(R (R Z2716 u84 84) u114 114),Z6888,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),Z4216,(R Z7650 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),Z5236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6098,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7038 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4568 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5374 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z6538 u28 28),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3353,Z7146,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z770 12),(R Z4985 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1658 u80 80),Z5544,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2497,(R Z6779 u80 80),Z2497,Z2497⟩,⟨Z3570,(R Z7298 u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3873,Z7499,(R u12 Z158 12)⟩,⟨(R u117 Z1058 117),(R Z5136 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z5761,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2772,Z6906,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),(R Z4284 u90 90),Z7728,(R u7 Z342 7)⟩,⟨Z1222,Z5270,Z1222,Z1222⟩,⟨(R Z2077 u120 120),(R Z6174 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7064,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z638,(R (R Z4707 u63 63) u127 127),Z638,Z638⟩,⟨(R Z1496 u125 125),(R (R (R Z5411 u63 63) u90 90) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2273 107),Z6682,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3427,Z7174,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5020 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5586 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2576,Z6804,Z2576,Z2576⟩,⟨Z3615,Z7364,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4068,Z7533,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5166 u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1948 u46 46),(R (R Z5837 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2881 56),(R Z6934 u80 80),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4376,(R Z7764 u28 28),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R Z5320 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6327 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3118,(R Z7085 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R (R Z5463 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,Z6727,Z2336,Z2336⟩,⟨Z3472,Z7210,Z3472,Z3472⟩⟩,⟨⟨Z884,(R Z5060 u84 84),Z884,Z884⟩,⟨(R u99 Z1792 99),Z5625,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2647 99),Z6837,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3689,(R (R Z7413 u28 28) u80 80),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R Z7426 u80 80),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5067 u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z5632 u114 114),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u99 Z2658 99),(R Z6844 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z269,Z4083,Z7557,Z269⟩,⟨Z1110,(R Z5176 u84 84),Z1110,Z1110⟩,⟨Z1954,(R (R Z5852 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u56 Z2891 56),(R Z6941 u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4399 u114 114),Z7782,(R u65 Z430 65)⟩,⟨Z1341,(R Z5330 u90 90),Z1341,Z1341⟩,⟨Z2151,Z6359,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7091,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4936 u63 63) u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1585,(R Z5488 u114 114),Z1585,Z1585⟩,⟨(R (R Z2346 u110 110) u125 125),Z6735,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3498,Z7221,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,(R Z7455 u80 80),(R u65 Z33 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5092 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1845 99),(R (R Z5671 u63 63) u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2680,Z6873,Z2680,Z2680⟩⟩,⟨⟨Z297,(R Z4184 u84 84),Z7607,Z297⟩,⟨(R u7 Z1137 7),Z5208,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6022,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4515,Z7835,(R (R Z492 u76 76) u90 90)⟩,⟨Z1381,(R Z5353 u90 90),Z1381,Z1381⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6486,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3322,Z7124,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),Z4966,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R (R Z5520 u63 63) u127 127),Z1634,Z1634⟩,⟨Z2454,Z6758,Z2454,Z2454⟩,⟨Z3533,Z7278,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7481 u80 80),(R u65 Z66 65)⟩,⟨(R Z996 u28 28),(R Z5117 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1861,(R (R Z5716 u63 63) u127 127),Z1861,Z1861⟩,⟨(R u117 Z2752 117),Z6893,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4231 u114 114),(R Z7692 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z5242,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2042 56),(R Z6130 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7047,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4627 u114 114),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1461,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1461,Z1461⟩,⟨(R u12 Z2255 12),(R Z6563 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3376,Z7159,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z776 12),Z4994,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u65 Z1694 65),(R Z5560 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6787 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3591,Z7314,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3878,Z7516,(R (R Z190 u67 67) u84 84)⟩,⟨Z1076,(R (R Z5142 u84 84) u114 114),Z1076,Z1076⟩,⟨(R u117 Z1914 117),(R (R Z5773 u63 63) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2790 62),Z6918,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7740 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5291 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z6255 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7072 u28 28) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4905 u84 84) u90 90),Z649,Z649⟩,⟨(R u126 Z1535 126),Z5429,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2282,Z6702,Z2282,Z2282⟩,⟨Z3443,(R (R Z7192 u28 28) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),(R Z5036 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R Z5597 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2585,Z6814,Z2585,Z2585⟩,⟨Z3620,Z7386,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3735,(R Z7439 u80 80),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5073 u84 84) u90 90),Z917,Z917⟩,⟨Z1818,(R Z5641 u114 114),Z1818,Z1818⟩,⟨(R u56 Z2667 56),Z6850,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z285,Z4096,(R Z7578 u28 28),Z285⟩,⟨Z1118,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z1118,Z1118⟩,⟨Z1966,(R (R Z5868 u63 63) u127 127),Z1966,Z1966⟩,⟨(R (R u56 Z2900 56) u64 64),Z6955,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4419 u63 63) u127 127),Z7787,Z446⟩,⟨(R Z1365 u28 28),(R Z5335 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2162 u46 46),Z6386,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3201 126),Z7098,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4940 u90 90),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1601 u127 127),(R Z5497 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2423 u43 43),Z6739,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,Z7242,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R Z7459 u80 80),(R u1 Z37 1)⟩,⟨Z971,(R Z5097 u84 84),Z971,Z971⟩,⟨(R u99 Z1849 99),(R Z5687 u114 114),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u56 Z2684 56),Z6877,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4196,Z7625,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R Z5216 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z6058,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z6999 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4532 u114 114),Z7846,(R (R Z540 u67 67) u76 76)⟩,⟨Z1390,(R Z5361 u90 90),Z1390,Z1390⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6510,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3333,(R Z7131 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),Z4972,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,Z5530,Z1643,Z1643⟩,⟨Z2472,(R Z6764 u80 80),Z2472,Z2472⟩,⟨Z3547,Z7282,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7486 u80 80),(R u65 Z70 65)⟩,⟨(R Z1047 u53 53),(R Z5122 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1870,(R (R Z5737 u63 63) u127 127),Z1870,Z1870⟩,⟨(R u117 Z2761 117),Z6898,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4256 u90 90),Z7699,(R u7 Z335 7)⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨Z2057,Z6150,Z2057,Z2057⟩,⟨Z3018,(R Z7053 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z621,(R Z4651 u114 114),Z621,Z621⟩,⟨Z1476,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1476,Z1476⟩,⟨Z2259,Z6610,Z2259,Z2259⟩,⟨Z3385,Z7163,Z3385,Z3385⟩⟩,⟨⟨Z811,(R (R Z5001 u63 63) u127 127),Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5566 u114 114),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6793,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,(R Z4051 u84 84),(R Z7522 u28 28),Z194⟩,⟨Z1083,(R Z5149 u84 84),Z1083,Z1083⟩,⟨Z1928,(R (R Z5782 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u126 Z2818 126),Z6923,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4340,(R Z7745 u28 28),(R Z386 u80 80)⟩,⟨(R u57 Z1245 57),(R Z5301 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2093 57),(R Z6298 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3103,(R Z7077 u80 80),Z3103,Z3103⟩⟩,⟨⟨Z653,(R Z4909 u84 84),Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5437 u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2310,(R Z6716 u80 80),Z2310,Z2310⟩,⟨Z3451,(R Z7198 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z875,(R Z5045 u114 114),Z875,Z875⟩,⟨Z1756,Z5603,Z1756,Z1756⟩,⟨Z2635,Z6823,Z2635,Z2635⟩,⟨Z3663,(R Z7400 u80 80),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R Z7444 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5078 u84 84) u90 90),Z940,Z940⟩,⟨Z1833,(R (R Z5652 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2671 56),Z6858,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z289,(R Z4124 u84 84),Z7586,Z289⟩,⟨Z1124,(R Z5193 u90 90),Z1124,Z1124⟩,⟨(R Z1974 u110 110),(R Z5970 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2938 57),Z6976,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z459,(R (R Z4467 u63 63) u127 127),Z7804,Z459⟩,⟨Z1372,(R Z5342 u90 90),Z1372,Z1372⟩,⟨(R Z2183 u110 110),Z6406,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3208 126),Z7103,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4946 u90 90) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),Z5509,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2428 107),Z6746,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,(R Z7249 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R Z7465 u80 80),(R u1 Z41 1)⟩,⟨Z977,(R Z5103 u84 84),Z977,Z977⟩,⟨(R u99 Z1853 99),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6885,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4211,Z7639,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5229 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6082,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),Z7023,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4563,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1427,(R Z5368 u90 90),Z1427,Z1427⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6527,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3341,Z7139,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z765 12),Z4981,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R Z1655 u80 80),Z5540,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6774,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3566,(R Z7294 u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5128 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),Z5745,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6903,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4267 u90 90),Z7721,(R u7 Z339 7)⟩,⟨(R u56 Z1201 56),(R Z5262 u114 114),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2069,Z6162,Z2069,Z2069⟩,⟨(R u121 Z3046 121),(R Z7058 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z631,(R Z4688 u114 114),Z631,Z631⟩,⟨Z1487,(R (R Z5403 u90 90) u114 114),Z1487,Z1487⟩,⟨(R u107 Z2269 107),Z6626,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3422,Z7167,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),Z5014,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1718,(R Z5575 u114 114),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6800,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3611,(R Z7356 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4059 u90 90),(R Z7527 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5155 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,(R Z5826 u114 114),Z1937,Z1937⟩,⟨(R u117 Z2863 117),Z6931,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4369,(R Z7759 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5313 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R (R Z6311 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,Z7082,Z3115,Z3115⟩⟩,⟨⟨(R Z673 u30 30),(R Z4914 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1574,Z5457,Z1574,Z1574⟩,⟨(R Z2319 u46 46),(R Z6721 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3456,Z7204,Z3456,Z3456⟩⟩,⟨⟨Z879,(R (R Z5057 u84 84) u90 90),Z879,Z879⟩,⟨(R Z1762 u114 114),(R Z5611 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2644,Z6833,Z2644,Z2644⟩,⟨Z3675,(R Z7407 u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R (R Z7449 u28 28) u80 80),(R u65 Z29 65)⟩,⟨Z954,(R (R Z5086 u84 84) u90 90),Z954,Z954⟩,⟨Z1838,(R (R Z5662 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2676,Z6869,Z2676,Z2676⟩⟩,⟨⟨Z293,(R Z4160 u84 84),(R Z7595 u28 28),Z293⟩,⟨Z1128,(R Z5201 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1981 7),(R Z5990 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z6987,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4488,Z7810,(R Z488 u76 76)⟩,⟨Z1376,(R Z5347 u90 90),Z1376,Z1376⟩,⟨(R Z2188 u110 110),Z6450,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3306 126),(R Z7118 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4955,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6752,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,(R Z7255 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7476 u80 80),(R u65 Z62 65)⟩,⟨Z986,(R Z5113 u84 84),Z986,Z986⟩,⟨Z1857,Z5710,Z1857,Z1857⟩,⟨(R (R Z2717 u84 84) u120 120),Z6889,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4223,Z7654,(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6111 u80 80),Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7039,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4583,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5375 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2238 107),(R Z6549 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3357,Z7147,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z771 12),Z4986,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1659,(R Z5545 u114 114),Z1659,Z1659⟩,⟨(R Z2501 u110 110),(R Z6780 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3572,(R Z7301 u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,(R Z7502 u28 28),(R u12 Z161 12)⟩,⟨(R u117 Z1062 117),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1902,(R Z5762 u114 114),Z1902,Z1902⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6907 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4288 u90 90),(R Z7735 u28 28),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R Z5271 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2078,(R Z6195 u28 28),Z2078,Z2078⟩,⟨(R u121 Z3059 121),(R Z7068 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z641,(R (R Z4708 u63 63) u127 127),Z641,Z641⟩,⟨(R Z1497 u125 125),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2274 107),Z6683,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3428,(R Z7178 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),Z5029,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5588,Z1729,Z1729⟩,⟨Z2579,Z6807,Z2579,Z2579⟩,⟨Z3616,Z7372,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4072,Z7537,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R Z5170 u84 84),Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R Z5838 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2884 56),(R (R Z6936 u28 28) u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R Z7765 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5321 u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2126 121),(R Z6342 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3119,Z7086,Z3119,Z3119⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4921 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1580,(R Z5467 u114 114),Z1580,Z1580⟩,⟨Z2339,Z6731,Z2339,Z2339⟩,⟨Z3473,Z7211,Z3473,Z3473⟩⟩,⟨⟨Z885,(R Z5062 u84 84),Z885,Z885⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5626 u114 114),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2649 99),(R Z6839 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3690,(R Z7417 u80 80),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R Z7428 u80 80),(R u1 Z7 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5068 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5633,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u99 Z2659 99),(R Z6845 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z270,Z4084,Z7559,Z270⟩,⟨Z1112,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1112,Z1112⟩,⟨Z1957,(R Z5855 u114 114),Z1957,Z1957⟩,⟨(R u56 Z2894 56),(R Z6942 u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4400 u114 114),Z7783,(R u65 Z431 65)⟩,⟨Z1358,(R Z5332 u90 90),Z1358,Z1358⟩,⟨(R Z2157 u46 46),(R Z6362 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 Z3181 62),Z7093,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z4937 u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨(R Z2347 u125 125),Z6736,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,Z7227,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3775,(R Z7456 u80 80),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5094 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1846 99),Z5680,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2681,Z6874,Z2681,Z2681⟩⟩,⟨⟨Z298,(R (R (R Z4187 u63 63) u84 84) u127 127),Z7608,Z298⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4516,Z7837,(R Z519 u43 43)⟩,⟨Z1386,(R Z5355 u90 90),Z1386,Z1386⟩,⟨(R u107 Z2221 107),(R Z6494 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3325,Z7126,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4967,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5522,Z1637,Z1637⟩,⟨Z2459,Z6759,Z2459,Z2459⟩,⟨Z3534,Z7279,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7482 u80 80),(R u65 Z67 65)⟩,⟨Z1023,(R Z5119 u84 84),Z1023,Z1023⟩,⟨Z1862,(R Z5732 u114 114),Z1862,Z1862⟩,⟨(R u117 Z2755 117),Z6895,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4245,(R Z7693 u28 28),(R u71 Z332 71)⟩,⟨Z1182,Z5245,Z1182,Z1182⟩,⟨(R u56 Z2044 56),Z6139,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7048,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,(R Z4628 u114 114),Z599,Z599⟩,⟨(R Z1469 u30 30),(R Z5390 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2256,Z6578,Z2256,Z2256⟩,⟨Z3378,Z7160,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z777 12),Z4995,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1695 65),Z5561,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6788 u80 80),Z2507,Z2507⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3879,Z7517,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1077,(R Z5143 u84 84),Z1077,Z1077⟩,⟨Z1919,(R Z5774 u114 114),Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z6919,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4316,(R Z7742 u28 28),(R u71 Z366 71)⟩,⟨Z1235,(R Z5292 u114 114),Z1235,Z1235⟩,⟨Z2083,Z6271,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7073 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z650,(R Z4906 u84 84),Z650,Z650⟩,⟨(R u126 Z1536 126),(R (R Z5430 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2285,Z6710,Z2285,Z2285⟩,⟨Z3446,(R Z7194 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z859,Z5040,Z859,Z859⟩,⟨Z1749,Z5598,Z1749,Z1749⟩,⟨Z2586,Z6816,Z2586,Z2586⟩,⟨Z3635,Z7390,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R Z7440 u80 80),(R u1 Z17 1)⟩,⟨Z921,(R (R Z5074 u84 84) u90 90),Z921,Z921⟩,⟨Z1829,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1829,Z1829⟩,⟨Z2668,Z6851,Z2668,Z2668⟩⟩,⟨⟨Z286,(R Z4100 u114 114),Z7582,Z286⟩,⟨Z1119,(R Z5185 u84 84),Z1119,Z1119⟩,⟨Z1969,(R Z5915 u28 28),Z1969,Z1969⟩,⟨(R (R u56 Z2902 56) u64 64),Z6965,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4420 u63 63) u127 127),Z7788,(R u12 Z452 12)⟩,⟨Z1368,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1368,Z1368⟩,⟨Z2166,Z6394,Z2166,Z2166⟩,⟨(R u126 Z3203 126),Z7099,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z705,(R Z4942 u90 90),Z705,Z705⟩,⟨(R Z1602 u127 127),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2425 u63 63),Z6742,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3509,Z7243,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3782,(R Z7462 u80 80),(R u1 Z38 1)⟩,⟨Z973,(R Z5100 u84 84),Z973,Z973⟩,⟨(R u99 Z1850 99),Z5691,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 Z2685 56),Z6879,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4199,Z7628,(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5220,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R Z6062 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z7003,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4551 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1391,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2225 107),Z6514,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3335,(R Z7132 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R Z4973 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1650,(R (R Z5531 u63 63) u127 127),Z1650,Z1650⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6769 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,Z7285,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7488 u80 80),(R u65 Z71 65)⟩,⟨(R Z1048 u53 53),(R Z5125 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1871,(R Z5738 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2764 117),Z6899,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4260 u90 90),Z7700,(R u7 Z336 7)⟩,⟨(R u56 Z1195 56),Z5251,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2058,Z6151,Z2058,Z2058⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R Z4652 u114 114),Z625,Z625⟩,⟨Z1479,(R (R Z5397 u90 90) u114 114),Z1479,Z1479⟩,⟨(R u12 Z2260 12),Z6611,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3386,Z7164,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R Z5006 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5567,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3608,Z7338,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u84 84),(R Z7523 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,(R Z5150 u84 84),Z1086,Z1086⟩,⟨Z1930,(R (R Z5788 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨Z387,Z4344,(R Z7746 u28 28),Z387⟩,⟨(R u57 Z1248 57),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6305 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3104,(R Z7078 u80 80),Z3104,Z3104⟩⟩,⟨⟨Z654,(R Z4910 u84 84),Z654,Z654⟩,⟨Z1553,(R (R Z5442 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2313,Z6717,Z2313,Z2313⟩,⟨Z3452,(R Z7200 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z876,(R (R (R Z5046 u63 63) u114 114) u127 127),Z876,Z876⟩,⟨(R Z1759 u114 114),(R (R Z5607 u63 63) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2640,Z6824,Z2640,Z2640⟩,⟨Z3665,(R (R Z7401 u28 28) u80 80),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R (R Z7445 u28 28) u80 80),(R u65 Z22 65)⟩,⟨Z941,(R (R Z5080 u84 84) u90 90),Z941,Z941⟩,⟨Z1834,Z5653,Z1834,Z1834⟩,⟨(R u56 Z2672 56),Z6859,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z290,(R (R Z4128 u84 84) u90 90),(R Z7591 u28 28),Z290⟩,⟨Z1125,(R Z5194 u90 90),Z1125,Z1125⟩,⟨(R Z1975 u110 110),Z5974,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2939 57),Z6978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z473,Z4475,Z7806,Z473⟩,⟨Z1373,(R Z5344 u90 90),Z1373,Z1373⟩,⟨(R Z2185 u110 110),Z6430,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7105,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4950 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨Z2429,(R Z6749 u80 80),Z2429,Z2429⟩,⟨Z3519,(R Z7251 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7466 u80 80),(R u1 Z42 1)⟩,⟨Z980,(R Z5105 u84 84),Z980,Z980⟩,⟨(R u99 Z1854 99),Z5700,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6886 u80 80),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4212,(R Z7646 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6083,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2957 121),Z7032,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4564,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5371 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6530,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3351,Z7141,Z3351,Z3351⟩⟩,⟨⟨Z768,Z4983,Z768,Z768⟩,⟨(R Z1656 u80 80),(R (R Z5541 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2485,Z6775,Z2485,Z2485⟩,⟨Z3568,(R Z7295 u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,Z7496,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5132 u84 84) u114 114),Z1054,Z1054⟩,⟨(R Z1897 u53 53),(R (R Z5746 u63 63) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6904,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4275 u90 90),Z7723,(R u7 Z340 7)⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨Z2071,Z6163,Z2071,Z2071⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7059,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z632,(R (R (R Z4691 u63 63) u114 114) u127 127),Z632,Z632⟩,⟨Z1490,(R (R Z5406 u90 90) u114 114),Z1490,Z1490⟩,⟨(R u107 Z2270 107),Z6666,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3424,Z7168,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R Z5015 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1723,Z1723⟩,⟨Z2561,Z6801,Z2561,Z2561⟩,⟨Z3613,(R Z7357 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4060 u90 90),(R Z7528 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1940,(R (R (R Z5827 u63 63) u114 114) u127 127),Z1940,Z1940⟩,⟨(R u117 Z2864 117),(R Z6932 u80 80),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4371,(R Z7760 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5315 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6325 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3116,Z7083,Z3116,Z3116⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4915 u84 84) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R Z5458 u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2320 u46 46),Z6725,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3458,(R Z7205 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z880,(R Z5058 u84 84),Z880,Z880⟩,⟨(R Z1763 u114 114),Z5615,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u99 Z2645 99),Z6834,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3677,(R Z7409 u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R (R Z7450 u28 28) u80 80),(R u65 Z30 65)⟩,⟨Z958,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z958,Z958⟩,⟨(R Z1839 u35 35),Z5664,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u56 Z2677 56),Z6870,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z294,(R Z4163 u84 84),(R Z7596 u28 28),Z294⟩,⟨Z1129,(R (R Z5202 u90 90) u114 114),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5998,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),Z6988,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4491 u114 114),Z7812,(R (R Z489 u76 76) u90 90)⟩,⟨Z1377,(R Z5350 u90 90),Z1377,Z1377⟩,⟨(R u107 Z2216 107),(R Z6455 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7120,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4960 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5515 u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),Z6753,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3527,(R Z7256 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7477 u80 80),(R u65 Z63 65)⟩,⟨Z989,(R (R (R Z5114 u63 63) u84 84) u127 127),Z989,Z989⟩,⟨Z1858,(R Z5711 u114 114),Z1858,Z1858⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6890,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,Z7674,(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),Z5239,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2031,Z6114,Z2031,Z2031⟩,⟨(R (R u121 Z2964 121) u125 125),Z7041,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4587 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5376 u90 90) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2242,(R Z6555 u28 28),Z2242,Z2242⟩,⟨Z3372,Z7148,Z3372,Z3372⟩⟩,⟨⟨Z773,Z4989,Z773,Z773⟩,⟨(R u1 Z1666 1),Z5549,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6782 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3574,(R Z7302 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z164,Z3875,Z7506,Z164⟩,⟨(R u117 Z1064 117),(R Z5138 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R (R Z5767 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6911,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4308 u90 90),(R Z7736 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5275,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),Z6210,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7069 u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z644,(R (R Z4731 u63 63) u127 127),Z644,Z644⟩,⟨(R Z1498 u125 125),Z5418,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2276 107),Z6686,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3433,Z7182,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z851 65),Z5031,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5590,Z1735,Z1735⟩,⟨Z2581,(R Z6808 u28 28),Z2581,Z2581⟩,⟨Z3617,Z7375,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z247,Z4076,Z7541,Z247⟩,⟨Z1104,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1104,Z1104⟩,⟨(R Z1950 u46 46),(R Z5841 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2885 56),(R Z6937 u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R Z7766 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6343 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,Z7087,Z3120,Z3120⟩⟩,⟨⟨Z683,Z4927,Z683,Z683⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,⟨(R (R Z2342 u110 110) u125 125),Z6732,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3489,Z7213,Z3489,Z3489⟩⟩,⟨⟨Z887,(R Z5063 u84 84),Z887,Z887⟩,⟨(R u99 Z1794 99),Z5627,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2651 99),(R Z6840 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3707,(R Z7418 u80 80),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34307 ok34307)
