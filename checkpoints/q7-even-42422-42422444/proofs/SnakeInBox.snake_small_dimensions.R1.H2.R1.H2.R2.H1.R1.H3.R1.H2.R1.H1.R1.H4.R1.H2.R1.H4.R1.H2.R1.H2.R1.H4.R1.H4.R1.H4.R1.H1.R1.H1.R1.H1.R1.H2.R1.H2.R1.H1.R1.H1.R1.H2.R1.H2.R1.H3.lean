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
private def s18585 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630469672) (lf 90117) (lf 90117)) (node (lf 11068532859376786292772) (lf 7969732104954111623176) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777753) (lf 8560262142076933308496) (lf 1777753) (lf 1777753)) (lf 3473729)) (node (node (lf 6346382602072256233604) (lf 14227767348) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091751) (lf 747674506507845644) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 3391869)) (node (node (lf 5972877321) (lf 128655746220096) (lf 5972877321) (lf 5972877321)) (node (lf 46734412161093) (lf 7969786154746709934100) (lf 46734412161093) (lf 46734412161093)) (lf 7449960551) (lf 13690830859)) (node (node (lf 15235063971) (lf 15704342628) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 127555697704992) (lf 44535388872717) (lf 44535388872717)) (lf 3195139) (lf 1008892085149630492))) (node (node (node (lf 873787397950750852) (lf 819749696892747820) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154468903) (lf 7969786148149640167432) (lf 3154468903) (lf 3154468903)) (lf 136903762026697) (lf 3178833)) (node (node (lf 1695919) (lf 8486421108292781178934) (lf 1695919) (lf 1695919)) (node (lf 16644571321) (lf 936849886958714892) (lf 16644571321) (lf 16644571321)) (lf 1908841) (lf 954848888546885643)) (node (node (lf 6862900449933387776138) (lf 9150639012831959007304) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1892547) (lf 747680004065984534) (lf 1892547) (lf 1892547)) (lf 1657385143260282928) (lf 15436177510)) (node (node (lf 94569074278532) (lf 6051162634893771505672) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695947) (lf 8560036937906308562980) (lf 1695947) (lf 1695947)) (lf 3260687) (lf 1116987273641295912))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 8560226073697495678984) (lf 1450033) (lf 1450033)) (lf 1745101) (lf 3342687)) (node (node (lf 1812111379) (lf 126456051843126) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405495) (lf 7674539170375017906196) (lf 106115691405495) (lf 106115691405495)) (lf 7047028777) (lf 9328951336)) (node (node (lf 86322065875085) (lf 9150621000632472748108) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270277) (lf 7674755344256643710998) (lf 14564270277) (lf 14564270277)) (lf 1859763) (lf 774704904525938716)) (node (node (lf 57727112241189) (lf 828743704423596040) (lf 57727112241189) (lf 57727112241189)) (node (lf 1008921229322190992) (lf 936849888703545382) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3522845) (lf 12214255656))) (node (node (node (lf 352267) (lf 105559827677236) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 7674512144379207122956) (lf 12550856883) (lf 12550856883)) (lf 123709958062288) (lf 3408241)) (node (node (lf 117108525670547) (lf 126456320278586) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 828752501322055700) (lf 106115691389105) (lf 106115691389105)) (lf 129207851638955) (lf 981884780365135883)) (node (node (lf 14966579355) (lf 1008926170010091610) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 936838887815544864) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 8486367050803601473564)) (node (node (lf 102815948431523) (lf 738665108095631368) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486509076) (lf 7969930285327948841008) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244337) (lf 1008918473160097832)))) (node (node (node (node (lf 286739) (lf 136347495727144) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 6494001586253917896712) (lf 97318390292621) (lf 97318390292621)) (lf 66526426865737) (lf 3178821)) (node (node (lf 385055) (lf 15033172020) (lf 385055) (lf 385055)) (node (lf 135802505322647) (lf 909804095509102604) (lf 135802505322647) (lf 135802505322647)) (lf 15638257891) (lf 3506557)) (node (node (lf 5972959241) (lf 918844281857867848) (lf 5972959241) (lf 5972959241)) (node (lf 97926090784102505085681668) (lf 1044936278552674324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407344877774) (lf 14227767307)) (node (node (lf 12013887651) (lf 666607519896076296) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 972885277557686304) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3482023) (lf 1035913683048103964))) (node (node (node (lf 4630585349) (lf 9150449846254446313516) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 936849886690279432) (lf 7449468967) (lf 7449468967)) (lf 12765696388194831515674) (lf 3391829)) (node (node (lf 5435957261) (lf 954863183272247350) (lf 5435957261) (lf 5435957261)) (node (lf 105015911276715) (lf 675621310113693716) (lf 105015911276715) (lf 105015911276715)) (lf 8121032807) (lf 1008892087766876188)) (node (node (lf 8043618172539877081226) (lf 954875277900152908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852101) (lf 1071939182068498454) (lf 48933703852101) (lf 48933703852101)) (lf 974931) (lf 85765396955164)) (node (node (lf 56628540153895) (lf 828739306377019400) (lf 56628540153895) (lf 56628540153895)) (node (lf 1958095) (lf 8560081973902582349860) (lf 1958095) (lf 1958095)) (lf 3227927) (lf 123151745187880))) (node (node (node (lf 188423) (lf 9150620983040286703660) (lf 188423) (lf 188423)) (node (lf 4362477609) (lf 8781695088973470040072) (lf 4362477609) (lf 4362477609)) (lf 12913153249393756454942) (lf 3514795)) (node (node (lf 14161191059) (lf 9150485882748046737466) (lf 14161191059) (lf 14161191059)) (node (lf 105015911309487) (lf 765693303332274196) (lf 105015911309487) (lf 105015911309487)) (lf 16644907238) (lf 900814492802809900)) (node (node (lf 1302559) (lf 136353133035596) (lf 1302559) (lf 1302559)) (node (lf 14027399305) (lf 765696601867157530) (lf 14027399305) (lf 14027399305)) (lf 958565) (lf 900805692213329948)) (node (node (lf 26940786647049) (lf 8559955857719852957704) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107586627) (lf 7674728331454972461094) (lf 6107586627) (lf 6107586627)) (lf 3211559) (lf 1008911876090232872))) (node (node (node (lf 1400971) (lf 1008916274136809524) (lf 1400971) (lf 1400971)) (node (lf 12550824083) (lf 8781316788803793485836) (lf 12550824083) (lf 12550824083)) (lf 15772475619) (lf 3539313)) (node (node (lf 116558702747794) (lf 8265060184905422045248) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953518256) (lf 7969732111551181389844) (lf 12953518256) (lf 12953518256)) (lf 129207784521898) (lf 12214255627)) (node (node (lf 2214830097) (lf 14630551642) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918090) (lf 792724797103849504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1693419988130267224) (lf 8265042150715703230492)) (node (node (lf 129205167022243) (lf 855758700152094728) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295802005) (lf 936856486981271620) (lf 14295802005) (lf 14295802005)) (lf 3473717) (lf 13690830888)))) (node (node (node (node (lf 1335429) (lf 1117021358502264872) (lf 1335429) (lf 1335429)) (node (lf 792728653582860428) (lf 7969741112153366380552) (lf 792728653582860428) (lf 792728653582860428)) (lf 6510288969) (lf 3408201)) (node (node (lf 1302673) (lf 1117019159478976564) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 6494001588452941152268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16577798375) (lf 774704907143184412)) (node (node (lf 50029725442067) (lf 116561655005256) (lf 50029725442067) (lf 50029725442067)) (node (lf 954875284611965122) (lf 8560172037099036901396) (lf 954875284611965122) (lf 954875284611965122)) (lf 131407076245678) (lf 14630871130)) (node (node (lf 55528357437477) (lf 96764875374624) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436465227) (lf 1044949469739221024) (lf 5436465227) (lf 5436465227)) (lf 3227913) (lf 128653330300956))) (node (node (node (lf 9463472261) (lf 9150503889449974857772) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 1071957875511640072) (lf 12819243183) (lf 12819243183)) (lf 999919527894007962) (lf 3539285)) (node (node (lf 9731940489) (lf 1008906378800791606) (lf 9731940489) (lf 9731940489)) (node (lf 104466155454634) (lf 7010438369321756573716) (lf 104466155454634) (lf 104466155454634)) (lf 8121032805) (lf 9328558120)) (node (node (lf 15944730714125) (lf 1008918473428697164) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 882806692101259286) (lf 48933166948361) (lf 48933166948361)) (lf 1007667) (lf 954848888546983964)) (node (node (lf 88859811120685952352403462) (lf 8559919828922833928200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223437) (lf 1044936279626416164) (lf 6510223437) (lf 6510223437)) (lf 3162395) (lf 837769590141796392))) (node (node (node (lf 79791760605864921497911300) (lf 837769590141796404) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105564995961004) (lf 6051198665889813790732) (lf 105564995961004) (lf 105564995961004)) (lf 14967070879) (lf 3457381)) (node (node (lf 12013756563) (lf 9150539925943575281722) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 909808493555613716) (lf 864796144030826654) (lf 864796144030826654)) (lf 1925227) (lf 112155286732811)) (node (node (lf 6375612447) (lf 1035944469373681748) (lf 6375612447) (lf 6375612447)) (node (lf 128107132035269) (lf 7969732114849716273178) (lf 128107132035269) (lf 128107132035269)) (lf 8121147447) (lf 85768618278940)) (node (node (lf 10920940892388331929636) (lf 6493929528659879837704) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1728707) (lf 8560289140584953397286) (lf 1728707) (lf 1728707)) (lf 3408169) (lf 918844280247222312))) (node (node (node (lf 80999653353768227677749252) (lf 112156897542196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716796102272647188) (lf 6051225687487578062860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15772442787) (lf 3408249)) (node (node (lf 12282159251) (lf 116561118134336) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 7010510426915794632724) (lf 14161584323) (lf 14161584323)) (lf 7315742765) (lf 1008908580441292858)) (node (node (lf 6510092321) (lf 1035951066443448416) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 936839987327189024) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136905708208312) (lf 918820092602056732)) (node (node (lf 1417261) (lf 972852292208558088) (lf 1417261) (lf 1417261)) (node (lf 1827033) (lf 972891881070067792) (lf 1827033) (lf 1827033)) (lf 3440955) (lf 1035944469373550632)))) (node (node (node (node (lf 1597579) (lf 864785690750517292) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 828755799051681800) (lf 1433647) (lf 1433647)) (lf 16711885013) (lf 3244363)) (node (node (lf 1433739) (lf 837769592960401462) (lf 1433739) (lf 1433739)) (node (lf 12886417590) (lf 7969786150348663422988) (lf 12886417590) (lf 12886417590)) (lf 16577847527) (lf 837755301926486044)) (node (node (lf 102815008792731) (lf 123158724870216) (lf 102815008792731) (lf 102815008792731)) (node (lf 1646787) (lf 8560226080294565445652) (lf 1646787) (lf 1646787)) (lf 7315529777) (lf 126453166162020)) (node (node (lf 88253503491431971867082756) (lf 972891876976427088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731147) (lf 828753601907441700) (lf 7449731147) (lf 7449731147)) (lf 3326221) (lf 837764092583575592))) (node (node (node (lf 10000375941) (lf 119858310889516) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 8560172030501967134728) (lf 16040452267) (lf 16040452267)) (lf 1794205) (lf 3473755)) (node (node (lf 14027202705) (lf 1035927976699265078) (lf 14027202705) (lf 14027202705)) (node (lf 855786745484361882) (lf 6051225691885624573972) (lf 855786745484361882) (lf 855786745484361882)) (lf 66527500738601) (lf 116553870016523)) (node (node (lf 1279039888305635348) (lf 1035940071327170636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729796874249) (lf 1071957876451164182) (lf 57729796874249) (lf 57729796874249)) (lf 111830139851395718072385586) (lf 1035913683047612444)) (node (node (lf 126456052433063) (lf 6051198663690790535176) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912724066449) (lf 8560289139485441769508) (lf 114912724066449) (lf 114912724066449)) (lf 3375389) (lf 1008906378532012072))) (node (node (node (lf 13422952585) (lf 12214255668) (lf 13422952585) (lf 13422952585)) (node (lf 1466419) (lf 828743704692031500) (lf 1466419) (lf 1466419)) (lf 53332690018337) (lf 3391851)) (node (node (lf 3557007381) (lf 119859250413626) (lf 3557007381) (lf 3557007381)) (node (lf 175926223028272) (lf 1044916484389994516) (lf 175926223028272) (lf 175926223028272)) (lf 109412288167125515646877738) (lf 425995)) (node (node (lf 6375596055) (lf 9150621005030519259220) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013001) (lf 101166075904032) (lf 119311039013001) (lf 119311039013001)) (lf 16712130743) (lf 819740900799725596)) (node (node (lf 90067113590792198824411146) (lf 693629111553441800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 972878686393663536) (lf 48933972254741) (lf 48933972254741)) (lf 3244331) (lf 1117002666804314152))) (node (node (node (lf 112711552868493) (lf 1008922871206674484) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 7453178237092054122508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 107598678076773038304280644) (lf 3506553)) (node (node (lf 1543675913) (lf 9150593972437638709312) (lf 1543675913) (lf 1543675913)) (node (lf 1859779) (lf 8560036929110215540756) (lf 1859779) (lf 1859779)) (lf 7315693645) (lf 981894679258415176)) (node (node (lf 2886000675) (lf 136354475212896) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 107764488110112) (lf 1679437) (lf 1679437)) (lf 1007675) (lf 954848889621086236)) (node (node (lf 26941055082509) (lf 6272631650169745866760) (lf 26941055082509) (lf 26941055082509)) (node (lf 1826967) (lf 8560226106682844512324) (lf 1826967) (lf 1826967)) (lf 3277119) (lf 1008926169741606952))))) (node (node (node (node (node (lf 286725) (lf 123152013983784) (lf 286725) (lf 286725)) (node (lf 11068532859376786292748) (lf 8191093033839028895752) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 53332287332425) (lf 3506497)) (node (node (lf 7526974222789667537028) (lf 14630469684) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015777091735) (lf 765688905285763084) (lf 105015777091735) (lf 105015777091735)) (lf 61029942616103) (lf 3416479)) (node (node (lf 2214764553) (lf 136352327729216) (lf 2214764553) (lf 2214764553)) (node (lf 55530505183301) (lf 8560081965106489327636) (lf 55530505183301) (lf 55530505183301)) (lf 13503516619794991923246) (lf 981901273039798283)) (node (node (lf 11476983971) (lf 16643981412) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 130854232637472) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3227907) (lf 8634085118581622439964))) (node (node (node (lf 1089541) (lf 837764095402262572) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 8560081958509419560968) (lf 4228243499) (lf 4228243499)) (lf 1117015867454554312) (lf 3211601)) (node (node (lf 927837191354318986) (lf 8633995060882726027318) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1531963) (lf 1044936278015803404) (lf 1531963) (lf 1531963)) (lf 7047274597) (lf 954848892238331932)) (node (node (lf 8043492070650799079562) (lf 128656283091016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1892559) (lf 101165136347158) (lf 1892559) (lf 1892559)) (lf 1657384043480219696) (lf 16643981323)) (node (node (lf 11074289796) (lf 6124949611188743929864) (lf 11074289796) (lf 11074289796)) (node (lf 14966972619) (lf 7969759141945038684196) (lf 14966972619) (lf 14966972619)) (lf 3293455) (lf 11543085096))) (node (node (node (lf 13221798021) (lf 1053936877919043628) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 8191327221019652587528) (lf 35737416605737) (lf 35737416605737)) (lf 1745053) (lf 3408225)) (node (node (lf 10134659219) (lf 128655075131446) (lf 10134659219) (lf 10134659219)) (node (lf 106115691405487) (lf 7969687075554907602964) (lf 106115691405487) (lf 106115691405487)) (lf 66527500509225) (lf 136348770959400)) (node (node (lf 10537361557) (lf 126457528238156) (lf 10537361557) (lf 10537361557)) (node (lf 15638012101) (lf 8560226081394077073430) (lf 15638012101) (lf 15638012101)) (lf 1728691) (lf 9150359765465805717532)) (node (node (lf 26940786663433) (lf 7010429355525432049672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229322158224) (lf 972878685722574886) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178785) (lf 864793387331960872))) (node (node (node (lf 614411) (lf 12885426228) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 7969660049559096819724) (lf 12282388643) (lf 12282388643)) (lf 1859683) (lf 3441009)) (node (node (lf 117108525670533) (lf 128655343566906) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115624272048) (lf 7010501419716539875348) (lf 106115624272048) (lf 106115624272048)) (lf 130857656139978) (lf 981884783653765174)) (node (node (lf 12819095703) (lf 8634085152666482901082) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 972867685371379744) (lf 58829979623499) (lf 58829979623499)) (lf 13872496543863466164312) (lf 9150449837458353291292)) (node (node (lf 129204227498147) (lf 747672307484590088) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564368581) (lf 936853188446388286) (lf 14564368581) (lf 14564368581)) (lf 3375413) (lf 112156897542184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 828753600028393480) (lf 95119232770189) (lf 95119232770189)) (lf 5973385289) (lf 3195205)) (node (node (lf 647215) (lf 126450683117620) (lf 647215) (lf 647215)) (node (lf 7010591510958326464662) (lf 936825693675978764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 128108608643239) (lf 3539325)) (node (node (lf 1261056276323008520) (lf 9150503904843137646664) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 97926681079912863791333380) (lf 1071957876316946452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407344877742) (lf 1008926169741606923)) (node (node (lf 15235113123) (lf 81372115107860) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531337228) (lf 999906875724562464) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3514795) (lf 1116978477548732444))) (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 972878683709308936) (lf 7449600047) (lf 7449600047)) (lf 14967070875) (lf 3424597)) (node (node (lf 5435957257) (lf 8486457137089800208438) (lf 5435957257) (lf 5435957257)) (node (lf 105015911276699) (lf 6051207677487115059220) (lf 105015911276699) (lf 105015911276699)) (lf 7047274569) (lf 10469212171)) (node (node (lf 1286173) (lf 8486457149184428113996) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 7969732112650693017622) (lf 57729796874309) (lf 57729796874309)) (lf 974899) (lf 819740897712603164)) (node (node (lf 56628540137507) (lf 7231754255613330292744) (lf 56628540137507) (lf 56628540137507)) (node (lf 1712209) (lf 882806693040783396) (lf 1712209) (lf 1712209)) (lf 3277079) (lf 6711312424))) (node (node (node (lf 319495) (lf 9150638997438796218412) (lf 319495) (lf 319495)) (node (lf 91880723694654925561987088) (lf 5534689831825006821388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12913153249393756454942) (lf 3375461)) (node (node (lf 10403111059) (lf 918836585276473402) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309471) (lf 792714901499150356) (lf 105015911309471) (lf 105015911309471)) (lf 15638249672) (lf 100064886702132)) (node (node (lf 2214846491) (lf 119860995244116) (lf 2214846491) (lf 2214846491)) (node (lf 15638143177) (lf 101165404782618) (lf 15638143177) (lf 15638143177)) (lf 958549) (lf 918820090991247388)) (node (node (lf 57727649128485) (lf 675614713043927048) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107586579) (lf 7969876236634862157862) (lf 6107586579) (lf 6107586579)) (lf 3227943) (lf 105559827677224))) (node (node (node (lf 1663115) (lf 1117002666804314164) (lf 1663115) (lf 1663115)) (node (lf 837769598262853778) (lf 7231799293808627335180) (lf 837769598262853778) (lf 837769598262853778)) (lf 15504007363) (lf 3359091)) (node (node (lf 116558232961156) (lf 8486421113790339317824) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 8560027921910960783380) (lf 1597507) (lf 1597507)) (lf 893035) (lf 900822189384204346)) (node (node (lf 4362346525) (lf 9150639022727563657306) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 101166210138144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 136904835801273) (lf 9150485866255372320796)) (node (node (lf 6862972516324592599178) (lf 882780298318970888) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972894631594852500) (lf 999906881764573252) (lf 972894631594852500) (lf 972894631594852500)) (lf 3506485) (lf 981901273039798312)))) (node (node (node (node (lf 1597573) (lf 15704342568) (lf 1597573) (lf 1597573)) (node (lf 96768634470540) (lf 8191102041038283653128) (lf 96768634470540) (lf 96768634470540)) (lf 8120967257) (lf 3457353)) (node (node (lf 1433745) (lf 15435874356) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 7969741114352389636108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257831) (lf 85765396856843)) (node (node (lf 50031738724379) (lf 9150566955237920948296) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 7674755343157132083220) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449944145) (lf 1117015860944044043)) (node (node (lf 55528894308389) (lf 792723702625468452) (lf 55528894308389) (lf 55528894308389)) (node (lf 6376005711) (lf 1044953867785797664) (lf 6376005711) (lf 6376005711)) (lf 3178765) (lf 136349911810076))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 7453367386077380771848) (lf 16040468655) (lf 16040468655)) (lf 1843419) (lf 3359067)) (node (node (lf 11879456909) (lf 8486511180285328752694) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454618) (lf 7969669061156398088212) (lf 104466155454618) (lf 104466155454618)) (lf 7047258185) (lf 102263909990440)) (node (node (lf 18143888187405) (lf 8486511192379956658252) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 936849887629803542) (lf 57729259970569) (lf 57729259970569)) (lf 811091) (lf 981870486713860124)) (node (node (lf 100067236438178) (lf 5534689829625983565832) (lf 100067236438178) (lf 100067236438178)) (node (lf 6510223433) (lf 7969876235535350530084) (lf 6510223433) (lf 6510223433)) (lf 3195163) (lf 918834384642424872))) (node (node (node (lf 9664798852) (lf 954863182198259764) (lf 9664798852) (lf 9664798852)) (node (lf 97318457409680) (lf 6124985642184786214924) (lf 97318457409680) (lf 97318457409680)) (lf 1008928926708908190) (lf 3506533)) (node (node (lf 14161240211) (lf 116560715481146) (lf 14161240211) (lf 14161240211)) (node (lf 860289795624386718) (lf 936830091722489876) (lf 860289795624386718) (lf 860289795624386718)) (lf 61030076604459) (lf 116553870114827)) (node (node (lf 4228112411) (lf 1053958868151599188) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906181) (lf 7969741122048971030554) (lf 128107668906181) (lf 128107668906181)) (lf 7986798647) (lf 1116978477548339228)) (node (node (lf 10920940888539839889416) (lf 828744803935240200) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728659) (lf 7969786166841337839658) (lf 1728659) (lf 1728659)) (lf 3457321) (lf 954873077803057192))) (node (node (node (lf 81000833945388945089052676) (lf 1035940071326974004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387172460461588500) (lf 6125012663782550487052) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1053968771877191842) (lf 3424633)) (node (node (lf 12282224791) (lf 119859653066816) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 7231871355800711905300) (lf 15235326147) (lf 15235326147)) (lf 893029) (lf 12482723851)) (node (node (lf 87046201075363972919820304) (lf 1117015860944076896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8634004080183119200394) (lf 972868784883023904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1121531562716496056) (lf 8486421093999130017820)) (node (node (lf 26941055131685) (lf 1044909887320227848) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777815) (lf 1044949475108126800) (lf 1777815) (lf 1777815)) (lf 3473723) (lf 1053958868151468072)))) (node (node (node (node (lf 1335443) (lf 1008900880973856812) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 828759097586614280) (lf 3288719399) (lf 3288719399)) (lf 15101272265) (lf 3342667)) (node (node (lf 1695883) (lf 8265042165009354391606) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 8560081960708442816524) (lf 136352328261814) (lf 136352328261814)) (lf 16040911015) (lf 864776899690758172)) (node (node (lf 102814874558611) (lf 1117002666804543560) (lf 102814874558611) (lf 102814874558611)) (node (lf 1695945) (lf 8191327227616722354196) (lf 1695945) (lf 1695945)) (lf 7047094321) (lf 136348770959460)) (node (node (lf 88255274378863047984037892) (lf 5460866824533992112136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449862223) (lf 7674593222366639472676) (lf 7449862223) (lf 7449862223)) (lf 3162383) (lf 864785690750451752))) (node (node (node (lf 11074117765) (lf 1008900881242652716) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 7674755336560062316552) (lf 12819226791) (lf 12819226791)) (lf 1843413) (lf 3539291)) (node (node (lf 936845489248239752) (lf 1053942375477182518) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564735) (lf 6125012668180596998164) (lf 1564735) (lf 1564735)) (lf 57731139051561) (lf 116557561364520)) (node (node (lf 1279039888305635340) (lf 1053954470105088076) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57730333745161) (lf 7453367393773962166294) (lf 57730333745161) (lf 57730333745161)) (lf 2023651) (lf 1116978477548240924)) (node (node (lf 1035927981531652258) (lf 6124985639985762959368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1008921229322191048) (lf 828759099599880230) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3391773) (lf 100062269456424))) (node (node (node (lf 109960827576452) (lf 1035930175722176564) (lf 109960827576452) (lf 109960827576452)) (node (lf 3691421747) (lf 7010429357724455305228) (lf 3691421747) (lf 3691421747)) (lf 53332689952801) (lf 3457387)) (node (node (lf 5704491029) (lf 123157785346106) (lf 5704491029) (lf 5704491029)) (node (lf 175926223028256) (lf 6125057704176870785044) (lf 175926223028256) (lf 175926223028256)) (lf 131407411962059) (lf 837769595577647158)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (node (lf 128107132035209) (lf 855774093314916384) (lf 128107132035209) (lf 128107132035209)) (lf 2023655) (lf 7822257242551085383708)) (node (node (lf 90068884478223274941366282) (lf 6051225685288554807304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308436063486623812) (lf 1044936280431722544) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260715) (lf 13422362664))) (node (node (node (lf 95118293049477) (lf 116554944118836) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 7674539165976971395084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 107598678076773038304280612) (lf 3539321)) (node (node (lf 5972877333) (lf 123158187999296) (lf 5972877333) (lf 5972877333)) (node (lf 15235375299) (lf 828759098391920660) (lf 15235375299) (lf 15235375299)) (lf 7315693613) (lf 109960491728968)) (node (node (lf 11208532131) (lf 1117019159478976612) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 111063023042592) (lf 44535388921925) (lf 44535388921925)) (lf 1007725) (lf 9150539909450900865052)) (node (node (lf 59926672416805) (lf 6493992579054663139336) (lf 59926672416805) (lf 59926672416805)) (node (lf 16577716375) (lf 8191327254005001420868) (lf 16577716375) (lf 16577716375)) (lf 3350935) (lf 119853479051304))))) (node (node (node (node (node (lf 155659) (lf 15033172008) (lf 155659) (lf 155659)) (node (lf 11068532857727317475340) (lf 8560027915313891016712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 66526963769429) (lf 3522881)) (node (node (lf 7527046286980775231620) (lf 123152013983796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107859607) (lf 101164465258508) (lf 101717107859607) (lf 101717107859607)) (lf 13208400238713586335782) (lf 3441021)) (node (node (lf 5972959253) (lf 7822338331533634011208) (lf 5972959253) (lf 5972959253)) (node (lf 55531042054213) (lf 882806691967041556) (lf 55531042054213) (lf 55531042054213)) (lf 131407411994831) (lf 1008922874092453972)) (node (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (node (lf 12248998395249496195084) (lf 909831583300042784) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3252619) (lf 9150593952646429409308))) (node (node (node (lf 872488965) (lf 9150422824656682041388) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 882806691161735176) (lf 7449468971) (lf 7449468971)) (lf 1794139) (lf 3244369)) (node (node (lf 1187857) (lf 9150503894947532996662) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 7969903243938975268876) (lf 34638576050203) (lf 34638576050203)) (lf 57731273498697) (lf 981870486713761803)) (node (node (lf 8043618172539944263818) (lf 136352864600136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 126457663258818) (lf 972859988789952534) (lf 126457663258818) (lf 126457663258818)) (lf 1007735) (lf 16644137080)) (node (node (lf 94569074278532) (lf 6272523563778688778248) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 828759099465662500) (lf 16040714443) (lf 16040714443)) (lf 3326223) (lf 105557411659816))) (node (node (node (lf 7231862348606289805445) (lf 1116987273641754668) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288703017) (lf 8560262102494514708488) (lf 3288703017) (lf 3288703017)) (lf 1679517) (lf 3440993)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (node (lf 106115691405471) (lf 738671705165398036) (lf 106115691405471) (lf 106115691405471)) (lf 136904835915977) (lf 327691)) (node (node (lf 10537312397) (lf 9150639015030982262860) (lf 10537312397) (lf 10537312397)) (node (lf 13490495625) (lf 738675003700281370) (lf 13490495625) (lf 13490495625)) (lf 135255098540210) (lf 819740897712701468)) (node (node (lf 57727649128487) (lf 7674512142180183867400) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229187940496) (lf 1044936279760633894) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195173) (lf 12482723880))) (node (node (node (lf 1155211) (lf 918844280247222324) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 8191020978444014092300) (lf 12282388627) (lf 12282388627)) (lf 6913040483) (lf 3457393)) (node (node (lf 85771907383428) (lf 136351925076026) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953567416) (lf 7231862348601457147924) (lf 12953567416) (lf 12953567416)) (lf 130857656139946) (lf 1008906378532012043)) (node (node (lf 14966579351) (lf 1053962166686482522) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 1044925280483049504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1693419988264583272) (lf 105563585773596)) (node (node (lf 129205167038635) (lf 792708304429383688) (lf 129205167038635) (lf 129205167038635)) (node (lf 14564368533) (lf 1071961177267748926) (lf 14564368533) (lf 14564368533)) (lf 3391797) (lf 1035940071326973992)))) (node (node (node (node (lf 1138821) (lf 1117019159478976552) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 7231871349203642138632) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 3227973)) (node (node (lf 81605370723245044590002182) (lf 136347495727156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651925158) (lf 972854491231813644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805726957799) (lf 3383707)) (node (node (lf 1269787) (lf 112163608428616) (lf 1269787) (lf 1269787)) (node (lf 117111478853827) (lf 7969849205141493235732) (lf 117111478853827) (lf 117111478853827)) (lf 1076488969238724782) (lf 1008926172627337306)) (node (node (lf 1351717) (lf 972858891627593748) (lf 1351717) (lf 1351717)) (node (lf 14027432133) (lf 936859778536783904) (lf 14027432133) (lf 14027432133)) (lf 3178761) (lf 10469802012))) (node (node (node (lf 4630683653) (lf 918828888695078956) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 999900281473581064) (lf 11879702699) (lf 11879702699)) (lf 14698569883) (lf 3473749)) (node (node (lf 3288604689) (lf 8634031089679745056822) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 6272568606372032331796) (lf 105015911211163) (lf 105015911211163)) (lf 7047274537) (lf 94560953106443)) (node (node (lf 18143888236565) (lf 9150539935839179931724) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 828753600967917590) (lf 44535120437257) (lf 44535120437257)) (lf 1007715) (lf 864776894657396764)) (node (node (lf 88858040197222780681601030) (lf 7453115184498247565320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 936849888569327652) (lf 53331750395977) (lf 53331750395977)) (lf 3408153) (lf 136347495333928))) (node (node (node (lf 1122313) (lf 128654404042796) (lf 1122313) (lf 1122313)) (node (lf 106114751783085) (lf 5682263784414951669772) (lf 106114751783085) (lf 106114751783085)) (lf 1576312652513787934) (lf 3391845)) (node (node (lf 12013723795) (lf 9150503897146556252218) (lf 12013723795) (lf 12013723795)) (node (lf 7084410014100092207262) (lf 101165002129428) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 136355080093896) (lf 102263909990452)) (node (node (lf 2214846487) (lf 1008922871475208276) (lf 2214846487) (lf 2214846487)) (node (lf 14564270217) (lf 936833390257373210) (lf 14564270217) (lf 14564270217)) (lf 958517) (lf 954848888547082268)) (node (node (lf 57727112224777) (lf 6051207670890045292552) (lf 57727112224777) (lf 57727112224777)) (node (lf 1745107) (lf 7969930279830390702118) (lf 1745107) (lf 1745107)) (lf 3260711) (lf 1116998268757737512))) (node (node (node (lf 1155085) (lf 13422362676) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 7453160222693544607756) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15504007331) (lf 3506547)) (node (node (lf 116558702747780) (lf 9150503900445091135552) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033730115) (lf 6494001592850987663380) (lf 5033730115) (lf 5033730115)) (lf 7315742821) (lf 981886979388424203)) (node (node (lf 6509830173) (lf 128657491050586) (lf 6509830173) (lf 6509830173)) (node (lf 129206509478091) (lf 882796790993436704) (lf 129206509478091) (lf 129206509478091)) (lf 136905708339416) (lf 109961632350236)) (node (node (lf 8633859947400709554314) (lf 909801896485847048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777875) (lf 1044942878038360132) (lf 1777875) (lf 1777875)) (lf 3522869) (lf 1008922871206674472)))) (node (node (node (node (lf 1204363) (lf 16643981352) (lf 1204363) (lf 1204363)) (node (lf 95119165653132) (lf 8560036922513145774088) (lf 95119165653132) (lf 95119165653132)) (lf 8120901705) (lf 3162443)) (node (node (lf 1695889) (lf 15704342580) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 8560036924712169029644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911075) (lf 85771235524636)) (node (node (lf 85232590831888008332066826) (lf 119860189937736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 954873085387358340) (lf 7969930269934786052116) (lf 954873085387358340) (lf 954873085387358340)) (lf 7449944113) (lf 15033171979)) (node (node (lf 55528894341157) (lf 118759604838488) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449747535) (lf 1071975465952673824) (lf 7449747535) (lf 7449747535)) (lf 3195149) (lf 94561490010152))) (node (node (node (lf 11074084997) (lf 954857685714108460) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 7674728314962298044424) (lf 11745452199) (lf 11745452199)) (lf 1794261) (lf 3391835)) (node (node (lf 11879456905) (lf 8634085132875273601078) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 8559964871516177481748) (lf 104466155389082) (lf 104466155389082)) (lf 7047258153) (lf 112159514787880)) (node (node (lf 10477894764999764770828) (lf 9150593979034708475980) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57730333810761) (lf 972878684648833046) (lf 57730333810761) (lf 57730333810761)) (lf 811059) (lf 1008892084880736284)) (node (node (lf 126455515504802) (lf 5682263782215928414216) (lf 126455515504802) (lf 126455515504802)) (node (lf 101553310987325458780586000) (lf 7969930278730879074340) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277083) (lf 954863182198259752))) (node (node (node (lf 109960827576452) (lf 1008906378532012084) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995960976) (lf 6272559594774731063308) (lf 105564995960976) (lf 105564995960976)) (lf 1843297) (lf 3539301)) (node (node (lf 7748434236364146507923) (lf 8634058113476532584506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 972858889278324756) (lf 1581121) (lf 1581121)) (lf 109412288176133265261609034) (lf 116557561364532)) (node (node (lf 6375596059) (lf 1117009263874310228) (lf 6375596059) (lf 6375596059)) (node (lf 119310502109321) (lf 747687700647411744) (lf 119310502109321) (lf 119310502109321)) (lf 16712130791) (lf 10469408796)) (node (node (lf 10920940892388331913224) (lf 7969669054559328321544) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1744981) (lf 1044936280029069354) (lf 1744981) (lf 1744981)) (lf 3522857) (lf 109957874253864))) (node (node (node (lf 81000834017446539126980612) (lf 1117004865827602484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 6272586616372495335436) (lf 1499191) (lf 1499191)) (lf 57731139018789) (lf 3449251)) (node (node (lf 100066162565266) (lf 1008911876358930496) (lf 100066162565266) (lf 100066162565266)) (node (lf 1663171) (lf 7674593213570546450452) (lf 1663171) (lf 1663171)) (lf 893005) (lf 12885426187)) (node (node (lf 2617548835) (lf 15033204832) (lf 2617548835) (lf 2617548835)) (node (lf 8634058123378647646346) (lf 999890383049900064) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1007723) (lf 9150503880653881835548)) (node (node (lf 26941055131661) (lf 1071931485487104008) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827027) (lf 7969930296323065118788) (lf 1827027) (lf 1827027)) (lf 3506491) (lf 1117009263874179112)))) (node (node (node (node (lf 1597587) (lf 1116987273641361452) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 7231916385199915925512) (lf 4228259887) (lf 4228259887)) (lf 16711950553) (lf 3457357)) (node (node (lf 1433759) (lf 8265060179407863906358) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 882806691430170636) (lf 16644513974) (lf 16644513974)) (lf 16577781927) (lf 900805692213133323)) (node (node (lf 120409073885339) (lf 13422592072) (lf 120409073885339) (lf 120409073885339)) (node (lf 1892553) (lf 8560262109091584475156) (lf 1892553) (lf 1892553)) (lf 1657385143260479568) (lf 819211)) (node (node (lf 94569074278532) (lf 5682227753418909384712) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712335) (lf 7969741127546529169444) (lf 1712335) (lf 1712335)) (lf 3211535) (lf 1008900880973791272))) (node (node (node (lf 13221601413) (lf 8634085127377715462188) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 8560199052099731406856) (lf 16040452263) (lf 16040452263)) (lf 1843405) (lf 3277151)) (node (node (lf 1204243) (lf 1116992771199893558) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 6272586620770541846548) (lf 35738356244535) (lf 35738356244535)) (lf 8121032777) (lf 119856096297000)) (node (node (lf 1279038238836817932) (lf 1117004865827799116) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12101532535098593321028) (lf 7674728322658879438870) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 2023603) (lf 10469310492)) (node (node (lf 26940786663461) (lf 6272559592575707807752) (lf 26940786663461) (lf 26940786663461)) (node (lf 8265082710607389065360) (lf 7969786164642314584102) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3440925) (lf 1035927976698888232))) (node (node (node (lf 106507) (lf 1116994970222805044) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 7231790286609372577804) (lf 3959857203) (lf 3959857203)) (lf 53332287299617) (lf 3285391)) (node (node (lf 5704687637) (lf 1116994970223149114) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047604256) (lf 6272631656766815633428) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407411962027) (lf 954863182198259723)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (node (lf 128107668906121) (lf 882795691481792544) (lf 128107668906121) (lf 128107668906121)) (lf 16577781943) (lf 7822284264148849655836)) (node (node (lf 90068884532267569981440010) (lf 828747002958528520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623764) (lf 7674728336952530599984) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3309867) (lf 954875276826345512))) (node (node (node (lf 112711552835717) (lf 1035944469373550644) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 7969687071156861091852) (lf 101717107957927) (lf 101717107957927)) (lf 107598678076771388835266596) (lf 3187075)) (node (node (lf 2214780937) (lf 1116998268758032448) (lf 2214780937) (lf 2214780937)) (node (lf 1613893) (lf 7231916391796985692180) (lf 1613893) (lf 1613893)) (lf 7315497005) (lf 954875276826345483)) (node (node (lf 11476967587) (lf 15435874404) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 114361557975072) (lf 44535388921869) (lf 44535388921869)) (lf 208915397509228) (lf 116558702215196)) (node (node (lf 59926672416781) (lf 828752500516749320) (lf 59926672416781) (lf 59926672416781)) (node (lf 2023575) (lf 8560262135479863541828) (lf 2023575) (lf 2023575)) (lf 3408193) (lf 1053962166686400552))))) (node (node (node (node (node (lf 286731) (lf 126450683117608) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 8781388844198808289288) (lf 97318390292645) (lf 97318390292645)) (lf 6510288981) (lf 3547567)) (node (node (lf 385035) (lf 1053965465221333044) (lf 385035) (lf 385035)) (node (lf 105015642841239) (lf 882782497342226444) (lf 105015642841239) (lf 105015642841239)) (lf 131407277777123) (lf 3473789)) (node (node (lf 5972860937) (lf 8265060189303468556360) (lf 5972860937) (lf 5972860937)) (node (lf 55531042086981) (lf 936849887495585812) (lf 55531042086981) (lf 55531042086981)) (lf 131407411994799) (lf 14227767303)) (node (node (lf 15235080355) (lf 136355146301546) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386380) (lf 936856480001851424) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3318163) (lf 123155772080156))) (node (node (node (lf 2483101701) (lf 864785693166534700) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 909828288926007304) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3375445)) (node (node (lf 1140957193) (lf 112162400469046) (lf 1140957193) (lf 1140957193)) (node (lf 11585104749883086422042) (lf 5682272796012252938260) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 57731273498665) (lf 1008892084880637963)) (node (node (lf 8043618171440365453450) (lf 8265096220299510841420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1646665) (lf 1044917583901622294) (lf 1646665) (lf 1646665)) (lf 974947) (lf 774704900767809564)) (node (node (lf 11544076420) (lf 6493884492663606050824) (lf 11544076420) (lf 11544076420)) (node (lf 1827023) (lf 7969786163542802956324) (lf 1827023) (lf 1827023)) (lf 3211543) (lf 116553870114856))) (node (node (node (lf 73735) (lf 11543543852) (lf 73735) (lf 73735)) (node (lf 4362477613) (lf 8560289124092278980616) (lf 4362477613) (lf 4362477613)) (lf 1008926177527169180) (lf 3490145)) (node (node (lf 12013707411) (lf 7527172404258653405242) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 747678904554356756) (lf 106115691372703) (lf 106115691372703)) (lf 136355080093896) (lf 94561490010123)) (node (node (lf 86321998758028) (lf 128656551526476) (lf 86321998758028) (lf 86321998758028)) (node (lf 15638077641) (lf 747682203089240090) (lf 15638077641) (lf 15638077641)) (lf 991349) (lf 864776894657495068)) (node (node (lf 57727112241161) (lf 7969660047360073564168) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107603027) (lf 1071957877524906022) (lf 6107603027) (lf 6107603027)) (lf 3162407) (lf 954868679756480552))) (node (node (node (lf 1269899) (lf 954873077803057204) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 8559955859918876213260) (lf 12550824099) (lf 12550824099)) (lf 7181475939) (lf 3482023)) (node (node (lf 954848892909928580) (lf 9150485886046581620800) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953567408) (lf 7674584206371291693076) (lf 12953567408) (lf 12953567408)) (lf 130857655943338) (lf 1008906381418037302)) (node (node (lf 14966841503) (lf 1117012562409193562) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 1071946878649925664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1693419988264583256) (lf 7822320292945868685340)) (node (node (lf 129205167055019) (lf 101164196823048) (lf 129205167055019) (lf 129205167055019)) (node (lf 119311307415701) (lf 909834889216999492) (lf 119311307415701) (lf 119311307415701)) (lf 3424565) (lf 1117004865827602472)))) (node (node (node (node (lf 1204357) (lf 15435874344) (lf 1204357) (lf 1204357)) (node (lf 96768634470564) (lf 7674593206973476683784) (lf 96768634470564) (lf 96768634470564)) (lf 66526963769417) (lf 3342661)) (node (node (lf 1187979) (lf 819252) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925142) (lf 7969732107153134878732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040927463) (lf 85771235426332)) (node (node (lf 50029859676187) (lf 9150539933640156676168) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111478853765) (lf 7969876226739257507860) (lf 117111478853765) (lf 117111478853765)) (lf 131407344681134) (lf 14630469643)) (node (node (lf 29140078370853) (lf 1044916485665652756) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695823) (lf 972891874627551264) (lf 1695823) (lf 1695823)) (lf 3211529) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 8633995055385167888428) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 1044936277747367944) (lf 11879702695) (lf 11879702695)) (lf 122610245001371) (lf 3490133)) (node (node (lf 5436088337) (lf 116560447045686) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 828744804740546580) (lf 102816351084699) (lf 102816351084699)) (lf 66527500754985) (lf 94567328481320)) (node (node (lf 18143888236557) (lf 116561923440716) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745221) (lf 7969786155846221561878) (lf 57730333745221) (lf 57730333745221)) (lf 1007699) (lf 918820090991149084)) (node (node (lf 88859811084653856798556166) (lf 7674476113383164837896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448841) (lf 999900283352629284) (lf 5436448841) (lf 5436448841)) (lf 3490073) (lf 426024))) (node (node (node (lf 4899282953) (lf 136350985551916) (lf 4899282953) (lf 4899282953)) (node (lf 106114751766673) (lf 666609712812425228) (lf 106114751766673) (lf 106114751766673)) (lf 1576312102422429726) (lf 3424613)) (node (node (lf 14161207443) (lf 112162668904506) (lf 14161207443) (lf 14161207443)) (node (lf 864796144299262110) (lf 855765297221861396) (lf 864796144299262110) (lf 864796144299262110)) (lf 16644907208) (lf 109955995041803)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (node (lf 15638012041) (lf 972862187813208090) (lf 15638012041) (lf 15638012041)) (lf 8121147495) (lf 1008892084880834588)) (node (node (lf 57727649128457) (lf 6124994647185017716744) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794259) (lf 8560226090190170095654) (lf 1794259) (lf 1794259)) (lf 3309863) (lf 12885426216))) (node (node (node (lf 42334217805837) (lf 954875276826345524) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461703188) (lf 7674521151578461880332) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15772442819) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 112163071557696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1614019) (lf 828753600833699860) (lf 1614019) (lf 1614019)) (lf 7315742797) (lf 981886982677020730)) (node (node (lf 53330676293661) (lf 136354072559706) (lf 53330676293661) (lf 53330676293661)) (node (lf 129206375243971) (lf 909818389160312864) (lf 129206375243971) (lf 129206375243971)) (lf 136905708339384) (lf 8265060165114212745244)) (node (node (lf 8633913991695749628042) (lf 936823494652723208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14564352151) (lf 936859785516154954) (lf 14564352151) (lf 14564352151)) (lf 3359031) (lf 116554944118824)))) (node (node (node (node (lf 1335435) (lf 837764092583641132) (lf 1335435) (lf 1335435)) (node (lf 96768634421388) (lf 6494019600652427411464) (lf 96768634421388) (lf 96768634421388)) (lf 14564368585) (lf 3195211)) (node (node (lf 1302667) (lf 16643981364) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 7969759128750899150860) (lf 136902151184567) (lf 136902151184567)) (lf 15504007335) (lf 819740903416971292)) (node (node (lf 85232590957989897410068490) (lf 9150593976835685220424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284611965060) (lf 8191291198819703324692) (lf 954875284611965060) (lf 954875284611965060)) (lf 7449747505) (lf 15033524320)) (node (node (lf 55528894275589) (lf 936856482887630916) (lf 55528894275589) (lf 55528894275589)) (node (lf 6375989323) (lf 6494001601647080685604) (lf 6375989323) (lf 6375989323)) (lf 3293453) (lf 819749693805658152))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 7969876220142187741192) (lf 12819226795) (lf 12819226795)) (lf 1794253) (lf 3440987)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (node (lf 102816283967642) (lf 693635708623208468) (lf 102816283967642) (lf 102816283967642)) (lf 66527500738633) (lf 116553870016519)) (node (node (lf 10477894764999764770828) (lf 123158993305676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 48933703852041) (lf 1044936278686892054) (lf 48933703852041) (lf 48933703852041)) (lf 679987) (lf 85768618180636)) (node (node (lf 126456052375714) (lf 666607513789169672) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912858317001) (lf 8560226089090658467876) (lf 114912858317001) (lf 114912858317001)) (lf 3326235) (lf 981884780365135912))) (node (node (node (lf 13422895236) (lf 100062269456436) (lf 13422895236) (lf 13422895236)) (node (lf 105564995944592) (lf 6493920523659648335884) (lf 105564995944592) (lf 105564995944592)) (lf 53332690018385) (lf 3359079)) (node (node (lf 1220629) (lf 9150566947541339553850) (lf 1220629) (lf 1220629)) (node (lf 35738356162593) (lf 999880487445200916) (lf 35738356162593) (lf 35738356162593)) (lf 109412288176133265261609002) (lf 119852807651339)) (node (node (lf 4228112407) (lf 14227898452) (lf 4228112407) (lf 4228112407)) (node (lf 128106595131529) (lf 792723697592205344) (lf 128106595131529) (lf 128106595131529)) (lf 2040055) (lf 7527091322972686172188)) (node (node (lf 1400875) (lf 8559964864919107715080) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 855785096081817648) (lf 46734814781461) (lf 46734814781461)) (lf 3195179) (lf 1035937872303685672))) (node (node (node (lf 95118293082253) (lf 13690830900) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 828747003226963980) (lf 34638307581975) (lf 34638307581975)) (lf 59930162274341) (lf 3473785)) (node (node (lf 2214780949) (lf 8634085138372831739968) (lf 2214780949) (lf 2214780949)) (node (lf 1728707) (lf 7969741118750436147220) (lf 1728707) (lf 1728707)) (lf 892973) (lf 981894675969933323)) (node (node (lf 2885984291) (lf 128657893703776) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 1044926379994693664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1007707) (lf 112160655638556)) (node (node (lf 24741897609229) (lf 6125057697579801018376) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728663) (lf 8191291225207982391364) (lf 1728663) (lf 1728663)) (lf 3244351) (lf 14227767336)))) (node (node (node (node (lf 1597603) (lf 11543150636) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 7674638242969750470664) (lf 7449485359) (lf 7449485359)) (lf 16711885001) (lf 3490125)) (node (node (lf 1695903) (lf 918834386253217846) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 909828289194442764) (lf 136352328261814) (lf 136352328261814)) (lf 9076870068535266394278) (lf 918820090991050763)) (node (node (lf 120409073868947) (lf 9150620998433449492552) (lf 120409073868947) (lf 120409073868947)) (node (lf 1695939) (lf 738672804677025814) (lf 1695939) (lf 1695939)) (lf 1657385143260479536) (lf 1138788)) (node (node (lf 11544076450) (lf 630578716770140168) (lf 11544076450) (lf 11544076450)) (node (lf 16040730831) (lf 8191102056431446442020) (lf 16040730831) (lf 16040730831)) (lf 3244303) (lf 94564711235624))) (node (node (node (lf 11074183301) (lf 9150593961442522431532) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 7969930263337716285448) (lf 16040583343) (lf 16040583343)) (lf 1843357) (lf 3318163)) (node (node (lf 1543675923) (lf 12214632502) (lf 1543675923) (lf 1543675923)) (node (lf 11732412989545260630046) (lf 828747003763834900) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 8121032745) (lf 123154631229480)) (node (node (lf 1279039888305586188) (lf 13691027532) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 99135754527527676485861384) (lf 8560172038198548529174) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1859795) (lf 774704901304713244)) (node (node (lf 22542605918217) (lf 6493920521460625080328) (lf 22542605918217) (lf 22542605918217)) (node (lf 941365585509941392) (lf 8560081975002093977638) (lf 941365585509941392) (lf 941365585509941392)) (lf 3490077) (lf 1053942375476805672))) (node (node (node (lf 221195) (lf 12482723892) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 7453151215494289850380) (lf 3959873587) (lf 3959873587)) (lf 1585320401054597152) (lf 3309935)) (node (node (lf 46732801187861) (lf 12483067962) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926222913568) (lf 6493992585651732906004) (lf 175926222913568) (lf 175926222913568)) (lf 131407411765419) (lf 954863185889493046)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (node (lf 8560262142083443753096) (lf 909817289648668704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2023607) (lf 864776897073512476)) (node (node (lf 129204361732267) (lf 8559982879317617229832) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544308434414017740820) (lf 7969876242132420296752) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3457325) (lf 981896874993221672))) (node (node (node (lf 112711552966797) (lf 1117009263874179124) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 738667307118886924) (lf 101717107957911) (lf 101717107957911)) (lf 107598678076773038304034852) (lf 3219847)) (node (node (lf 5972959255) (lf 12885721152) (lf 5972959255) (lf 5972959255)) (node (lf 55530505150531) (lf 7674638249566820237332) (lf 55530505150531) (lf 55530505150531)) (lf 1957999) (lf 981896874993221643)) (node (node (lf 12013838499) (lf 1117021358502264932) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 118759604551712) (lf 42336231399437) (lf 42336231399437)) (lf 3162371) (lf 9150566931048665137180)) (node (node (lf 59926403915789) (lf 7674584199774221926408) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568621060246) (lf 8560226109981379395658) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3440961) (lf 1117012562409111592))))))
set_option maxRecDepth 524288 in
private def p18585 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbde17c82f70a89171e2e381ae990f0e741924c7b888603aa63ac0b904a931be1a1832498a30e4c30a4c3180360392603c20d033d1a360b280f48d17058c11882e105060b32344c0a107791a1e21281168d070b1405146818302068a144c46909d10a1e14482870a8919fe1c0807286af0d5c02b467d8ad6133a33ac01f062519be1f383168b2f309c23e42f3868630b20edc0710b2e076a16dc57d0c0a0b6a178c2f305e215122d5c61f0d090a4e2e685ab01dd0a2e145853d052515fe02e8c6e834f012c0d343c9879215fa2e5c04b0b95076603081d88ccf02ac651465f80c63262227c39b089d197601f8c3080a3011c02844d98aea136226bc57509ad13562ba84d488fb152423e41ad809606b203ac05d00e9076e03081da822b017c08a411780be045a038c05d00e10d9e03183668363012c0d841af809606ba077c04901dd0d96031836486d3018c1b4407380ba01ca32dc3b1180d09c62a6827084df153413742738a9a09ca1f0c54b07c10f7e2a583de87bb152c1ee426d8a9a09b20eec06103b90dae031836a8acb151c2b244298aee10a2153c579054d15a62a3856887b7152c1ed447f8a9211fa23cc54908f111ee2a4847a8c9f19d432746498d061a022ddc6830b75002e337800a8c2b19f464a46078cfa1852302c6070c0917b630385ec8bab181c2ea45c18c0e1702323c6490c8d18be324862e8c3f192430f45bf8c9216fa32bc6670cb51876333861c8c27199c30946518cce19422c1c68d0b05190634686568bf717ec320460f8bf6183a31fc63f0cbd18f632e863c8b0319fc2c0460b8cfe182a2e2c67f0b8915f6345857c8d0b1a242be46818d0215f2336c6870af919ae342857c8a7319b429c45838cd614e2005c583001516062c0800a987b153463a4c3b8aae314261bc0691875307e0348c3c983b00fc61b437180d60dc2042c06501090dce035837286eb01ac1ba41ef80d207ba0f5c06903d507b603481ec8107019404140d380ce034a091c067024504860338120824f019c0934665806a30722fbc0b7183d06960bf81a48bbf11bc01042d78cce177a125c41f1845087610e80ad05ae092a2dac05f022e077464385b48b97089c0a982a50cca0afc2e5866f0bed186e2fd861a8b63164c33e85b0987300d461c444b806a0152046c44b011a31ec31e45a18b420232656c34f00a932ae05c839d014532a6008805298df31bc03a405b806e016a62ec03118b919a633486070c0a0b7a653c0b90b35185e33f86168b3701a411680a28007011c046859b0cfa16340288003034d0dde0358376994b08bc0514ca3865a0ed2650c0950142094a64fc4550899327604a82548b3f167c04645878b0e02322cfc59f0b2201422d2c5a50119326e048809d04a53266269836a992f091412387ce992b166c0464c9386960ffa0d3c1a7035d17e632e85f8992302841e1460d8cde1832647c0c318b131be637808c841700ec105817d033916762ce808c83b30a940ec4c8d80c20762645c15f0529322612182de990f19742ed4c65807e068a2eec03f18c9165e2ee863f0b2d020603280b3041a0202642c03700ad320e06c88949903159463fc57d0ce21a0c3404c7d8bd2174e33385d298f719742d04c798036003c0d146358d0618d216cc24905b119ce33a86728b47168c04646298d0618a263bc54d04ba09ba63ac25d04d931ce0af82d298b3058c62c4c5580623152638c66f0b95164633785908b0b01242c245958cfe1652040c03b0101175e33f85d698d7012c6354c6f8b3619f42c94c6d8b3e0232635c179035d307e01a8c1e98d300cc02945a98cde16a22c2c08d0b3e16142d480ee8d2319742da45c78d22171a633c23b052131960bd81a298c719f42e345b38cfe16ca630c08d0b6619fc2ce45878b0e168a092c0670249317e169823105d13176058805298b7030c07a46918cfa16322e7c12f0d21161e0d685870b9d1966341865898b30a0c07a41a78b9e02342c385a2833f067c00881a698af0d5402b466582f206b22c4c5890cc93156058805498a702d4129412980ce04a2167c09f059d314620c8570830f06140c38544989f044c09c4c4d8ce2179634185e49897090416c4c498ab20a5c2b84c4782fe0082612c17105b517be34685ee982318a434186428c6709bc2f3c57d184a179a315c5471821159e2a385668b7319d431545af8c661a342dc458b8b1616ba622c03f0341189e313868d0c65310e2de8c418cea179a61fc01b003a11ca61ec23703d530ee11a81ec8aff0f1c1e583c58612002c304867d0afd0eee1dd809507890fd61fc83f501a930e605a8052986f031c0724c1985ea306261ac06b07420bd41bb4c338186039249cc9391283128c2588940927324f425489389863039400d81a2985f024404a84528b5719742d54c2d864a124624484910a8930ae04d8020985313cc2a4847f184f15f43278c258cea1a120bfc17f03021512611c5570ad9308629d853f07fd307e1ad8054983b02d402a4c1b8466144260cc06b07420dc260bc2ef064930561ce83490649304e2be82d90d021a0c2fe4c118aa2104c2b34c0f8a8e159423d8c0d8ce21936341864c981715f42ef86670d0d30262bb83630851034e06981228377060c11a81ba980f13d41c14201848e13dc1004c05835207422b1c5470ac5300e1d783b31269) (ReplayFast.packedGroup 6 0x27624cec133025a2672305c30b0c16163a37dc4fb0df534be2ac82970add34b607b89f29a5703741f04d2984920b7a693c1bd037e2882692ccf51a471b341364d219656280407e8b62945728ac07f89d29a3f03dc4e94aaf9a3e03f40818aae9a3f2b3407c8b2285270a4c0d84d1d8aae15ba68dc1bd1445346658189bf038e2bb268bcd0b18ed2e6e5cd81c713fd19fe0e181bf174918660df8a408b630d7402c459180a600440d943658436069a060c0a902aa04c4213867f0b62030203ac0a7072e109c176837f06ca186430d85910c1a1664028830b032201d268ac0eb0886039262bc03718ad344e1c8837b06ca0c2430686189a2330ac192411587520c92060c0c102620452682c427022d0f460ad822b057d0bee1e882fb0a89340600880e499b3195c31c4b3d967a036406e8778967b1d4406d887a8b5f16bc09d4b0d879a2b462af8544950713e45414acf8066015a55fc559062d2ac629a8270955b119c23c4aa78a5214ac6874a83860612dc23c4a7589e6064c13885e90bd61944317847b0a660f721ebc53307ae11f2537c6610a450e2e336861d0715196e620864f19b209ba2d5c5ab0cb529ae03f82128e3700f4042428980d601a414445e78a9a179a331c64f0cc51c660d48bc48d871b0c25a871a8e2f153438647118aaa15ba386c66b0e0b310413645c78b8e014237dc19108fd1be620f85708de31bc4537837b14d51bc61be837f16791bbe66d82f28dd710742b846e78c5e0f6a29cc62f0a711b8e5668abf025e296236fc26f0bda19ec2b346db80ca01a468382108dab11ec366c6510bd11b2e25884a9097a1c6418e86fa8d6b096c06c826e8d67096c13746a3958a04bc52845e78bce30f204dc09b05391a5e2a386968d3301a453a8699025e04c4564469994ea01940348a55025a2a0a34bcc7f097e159204dcc7b01351a562bb857c8d1f12d423d458b81ba09bc68582f3880e097e1e383dc8137005c00a826b04be005400680e50136006420c83cd0aae334c179856c84bf005400680e5011e014c680806500ce09e412f86db0d2e1b2c36f825d04de17ac2c5862f154e1bc404c801703660f1c3718433086e1ad4373427984f2036c06c86d484f31a5406e86a284bf097c00a800d01ca026400b81b31a021a8c35d808f001a014c0328067154e1b3407f80fd02da271c20e870484bf005400680e50132005c0d9808f00a6340404b806900ce1acc34c86950d1e097c13785e30bd617bc31786cd04f226ec4d9827705a6270a13cc25f01fa042455682790a520f72366cac7136e2aa413b81c3159e0b8456546b3802a0034072808f00a6340437c86cd0d66096c13785eb0b1618bc375806500ce2a9c21986ef078e1bc61ee80ff020226da375c6f1080e05b40858ad5009e107c37546f9802a0034072808f00a6340403280670e2e1c445538ab1083e1be408989b501fa2ada37cc6bd0e1a1be40b6804f136d2ac655881130e1a101c0b68ad49563019c4da81011a092a9e5538a4b025e2aa2388c099002e06cc047800d00a610746808099012e01a403382d30e222ab4558471180ce2c3413b8ad10e212c364e1810116192b460898aba955b2ab41528aa68e2f005400680e5086610dc38b825f0132005c0d98d1104de17ac2c5862f0d6b01ac032840702da2b5408583e1158e293c568856b06fe2b640e386b49a23023c00680530d62101c0b68ad5158e26dc2b581c715b113661b184d89a1f0f74686c26f1a1717b43184c7b80ca0054006806718f6051a243c4870a89342633685890a392d263368abd8ca211e253ac06500d2019c53a8b4902662af2683c00d002e068a290c66d0b121482682c06500ce2b0c5a7813314f9340e12e86329a03005404b80f48ae3155c2b84a7b826604b453d4ccb999619aa67fccdb07b533f62bb864899f7151c2b1867119f31934324852d08f52a360988a8c8fa708d40c181b483ff1fbc3ee83030fa5062e2a685e50c9207fc13941898312062c2a24c6f81720f025fdc2ef18dd0dce1b9843706ed113622b844c97172fec22b845d17152fee5fd845b171133de116825299eb13cc0904c0d981a1592679c46708f933c61238c1299df00fc0754ced8c8e1a12675c069046e028a674c0430345339e235855d0a893386008805484af0e84670425184ae024c12845ff988217fa672c2c104c20ac23d6cce50f5a12d44464ce5897e12c43d5412188ca11ea076c0c5024103a6076800f01d1338e2dd864299c30bd41924317899615b2188c31100260c5a66fc66d0b12148a66ec25b0bda09b266dc62f0d0932f62768cbc99b314d423c4cd78c52193423c853307b532e627a8cb899ab157c1474cd3879a0faa668c66d0cae13622f8c5f1188231da667c1e5056d333602f806319660f1c31b8ccb8b720f72664c17108bd0e1e1d884f5070d080e1238202998f037c09e4cc583ca1392661c57d0a4a159a660c1e5056132fe30e8638854f09741534cb980c6017465c4cbd80c6018465a4cbb98fe159a65cc3b1070d32de02f805d02de04ea65ac46709b132ce1e3842898e708dc1568c72996311a427140318062020a657c15d01960482651c15d01e9076e110817903b53266054802b070201d264ac25301420efa2c3c05f0096089c0a985868bbf0d6402c449988e2177a24ac4950932151217cc4730a89)) (q (ReplayFast.packedGroup 6 0x384c40f866b0b72110417988369c2710e46128e110a9232ec7094e158a9232ec41c8e13848e2592708c549105624044318db9096a1f3a612c4eb1bad135e23384d692cb05c46f146698cd2148a331c6630a4517fe2bb857512c90ee661285ff04dd0ede1db83b89c1f0f7c6c08aac87070d8c1c14e0d85321be2705c5491b2938266c0847e88a70ffc1d384529c0f00e40754e0584b6162a1dec09f0779380e2058868991305c4644857c9c03004400d80ea9bff0ecc4824dfd81ba09ca4c3c575130d32362ba864885e7037417945d984b618ca005c177001617646464de582fa37b22b3c40d0acd35760b882de99871874316472799ca1c9c1608d5c92c715dc2ba8962997715d46f2452b998617b413685310a5632ea6fdc53104d9103e4a7840f122137e66f782b0918315442a788c09bef0ec41d9886499ff0ec467f4df58a8e29f26f9c2b3056a01a46f74df180ce01a415a4def84ce09a401046338a9a18ca4b5c5770aea25aa661c67b198537b611681ec812f30ac04b845299ff104467f482f89d620ba6aec55f1ab937ae0c7826c9bd304346044de78a9a378a6f2c57712d936f62bb8dbc9bc719246f0c5fd05bd377e0b78dd5027d377620c89869bb707e41394d139a26149429886de9a63303c33885351a61348e2958d229277065449d4dd982da04e26ebc84d09f626026eac54d0b7a1704620857d0a6209ba5fbc1d717ed374e0ca81930f392ac66208ab09ba306540c987a09a27151c6894dcf8a820ac26e6c2611619357e12d80d91abe04f2689cd990cd614ac6894dcb831e200a6e4c1910f511b5636a82729b8f153449d4dc58a9a255c6dc88369b8715343244c0d89da303455646e78dce194a6e0c43f02460ada3cdc19503261e6a6dfc3070c4d0f6e201830507b536f61e38cf29b770c1c66b456781ba159a6dcc1951b2936de0c787ee9a1b34341f04da19b42194a6dac26119ca0b042ac82970e4e0a326d9c1930f450e262ba83889b63156414b828c8b07096c2a9858298970aec6254daf8d9a09ca6d6c4b90fed33fe0b88cec991318146444cf38a9633fa56bc03b0109187e12d826c87b30f646794389860e13bc2a586850cd62b5c30f864f071207dc2274d3f9a7e15f26d5cda912e933760ca8272981713b4605493b99ba15f2421c26105820aca417c84309f613e44174843908613f449d4c0b89e213bc4164205981608126d4c40501be159a6d3c03b010536960b782da84e31b341384da38482083a2b3caa70acd368631783e09b3f01b410b4d9d8bd617b4317857d0a5e0f7a6cdcb1707bd36662a68cba99b7336c1f04d978562057c0914d958aea119c2768d93984e11ea03ec07d042536462ad85449b1f05b46764d8d82da1d7a6c5c5470a9222326c4c22d03dd35de20284f31aed361e00e801301d5361612d827087730ee40514d8381ba09ba65ac4ed1969340e2bc854d1a05360631786529aff057406581228acf159c5c5c6710c5317943148b8a9afb14dc1ee4d7b8802343a6bccd330ad135de2588a7c9aeb19c42b44d378c9219ac3388c411a6e15926b9c16f027d35c623284a309e62d226b7ccdb07bd2c2e5858517160d35b601082691ad70f4c2a24627878e32cc31383da9ad3335c3384d6781e20f4c06a4d658bfe0b7a6b1cafb15de06f4570445988b22c6a6a4c0130345349612782169a2731041374d058492337a668c6710ac52fde2a48ad78aea13b456b4b1b95aa2c5422d8b1a97170f7458bc53704dd2b5e2338cd092ff13cc4bf4a7d98fe15a222cc40108b2115c22e8b8b07b22b5a22cca7d17ee11645c34a7d87b22c5c22c8ad280eb128c6924027804e01d23a0c3a50e811c661768d12895f12bc38c444d87261132347c4f30d1d113e2768a7c8447055468241d98446076213ec3990cbd056e0ad844e830b061413e4cf389da33ca67ac4a319e9328e0658ca2995b02d4656448b891635226b0c53308510a9e02f8061054d357e621826e9abb0984146468f83261a3a253c4a7032213ec0904d5b845e06e26acc64d0ba1355e18a8441062509f613e81b6969f05ec0db4a8d89e611e210ec1f3043914361d2823909be143253ec30719e5247e27584f509e624ea3e8ca7d151a2d3a25ec4b30fa112ae25984ab097a25ea3ebc91f095212fc3eb491f8fb212b448f4d5593e6275c07b89c89aa71f4448d84bf0fa91f4626084bd101106b618383050fa102c60ba8227035900c605880309aa3013c40a4d4f81520e542bf4d4d88da008261bc48f02291d0626f83728e4f060c61b430b805e0cac23a830a8a17142c393873f03261d02393c18f03221d42285c7270e6e065439445098a1202842854d4b83ca083a6a4c53b0a7e061c11781b48b6302d42d84d4789f211e2592c1031649272e08289ca9a8b190c22f436582ea0d92676cced08bd29f6099812d14f9350e3238602818313cc2be402d805a03022fdc5fb089135060ba81ac9a7f17b41394c4d8aca31341374b5382f2069a549cb53025e2a4a69ec4fb032a34ee13986cd08fd31ae1108c6a86cb06f41b24a3b939a280407f89e0935f28ec1bf89ae9a7309841594bad837e2eb269bc52b04dd346e23384ed08f5285668d8a149a6b17941394b31966203f45bc42ab855609aa699c6711a631794136499d933a26dc4cd812f136926764ce899f0262) (ReplayFast.packedGroup 6 0x47c0f08df8823f008408f8df29c5b07946a58e2b842a374e05980829b970c1c556481b903621fa442c4b10952222a40dc30710e91ea63d488850322206a41dcdd31b9620ea29ac53504d938a608e88429c4f064c614c4f308fe19542f68dfb185111ae279846a97bf13ec5ef4e2583ca3392711c4f31c4311945a4477b8ef603743a94e1f8946256270ec0df0e69386e23484e489af090426b4bdf832a11aa4a5c94b17e92efe66b8cd08ceb004433a4ba9807202125d0c19308d529de2bb866a942b0cb45ef46638cc611fa411c823142a2812411c823038606fc5d44823974207245df417388b605ca40bc01f002e00446fc47999046205c0c9879892f7386c4bd8a769c3704cc53b4a73826604b4539460b80520bb41bf860b014e014270cce1917622f6c0de8bc49c3338640e581c1177538665d281c51731385e1818d469697152c3244abb9576294a59ac01300a92cae5318ac3025e2b5255dcabb025e2b1a53bca85025a29da4bdc13116952036595897b1012128c4064b2f831e06444464b2b897e12c4254880692f712d4256897a952b070c54a4a2b966a28aa4e8c9d1021203f459749d19c2e27424e6c9cd02122caa70bc0ff1441273650080ff13992cd608480fd166938562bb863298cb05fc63241eb831207aa6f3c4250245378611386149bb7024404f83be8c1f003c00e83128b33183c2cc45df816e177a6ebc0350345060e0c18235036536d66da81b9019e027407a4dc9806630ca3c3c03301d51d963c388fb02da1d923c3c17102d61e1a6e3c233193a306a698c23d037111ae698852708d534c669885649b8b155c70b4db981b60f8267dc4b109e6152467d85270a4a364a1d1c3a306e1195e2a1853d07fd08de11b82d289af119c328865709ae11ea2cfc0470b3d36d60c381b686170dec1854b2b81fa2caa6d9c19300e936b62348cc48b5713d42d54d9581be1aca696c0f91a59362e2a0853b0521135e26b818d03ae083a6c1ccc503ca373a6b5c5571ad5221e276888689af13b426b4aad89da2ab26bcc54d1b1535960c58d7883fb359463b418b8af607f40c58de09af3192433585fd1882376c16f4cdb8a96336a67cc54919f135de127824d014535ae20e856c9a9b00cc02a4d25989e347e6218c76928b13ac27a894497a701dc6924ba381e20a42592c54319a92abe1e383de924f104c4934a7d955e279c68f89c08987130c53e48d98aee15e446c4a998ab635aa364c06700d20ada357c6af009e1b2254bca9717a62a640fb8ba6952f2c940f981f9152d2c9654781f517452b461e78ad0877b02441de424384860752559c15f025127564ea8ad5138e03f455949d59a462c944ea4d2381ee03e44f84d11846e07ba678c23b036933661d38324984b1574605854492c70bbc688467f92c627f433f8b989817098c6054b37813e0c921f7c3ef0a89258e59b8962981709940104c05875a117a59bc1c9037a282a53ac55f07a609942a2440f970228bc07e8b36881329d4204840e94eb24944af840312f1102620484051231258e5dd867f1435032602080ea818f031c0648544929715ac5f4493b84ba10146bc485183522142480c40317e91a0e161868291ef01dc127821285a3024c04882d0909321240ca8890910f119c26a484b8aea257241bc307106d20f6262856c906f0c1448544f199b23022100c20112ea08044c08837040220f42788846907b104c2a3888f108e14ac0c7880a8ddf0964319420188860802235cd2308f50f662358d4c84031bbc4bb8201107a1bbc27685750a92253c420866b1882193c1ec483d91121bbe22186ee906f110c10041a580860692377c2010a8e10e465d8d770a8e20dc4ae88811b5a36e2100c2011306080437789788f3b212c31b46ef8f3a080441e84390a92261c44b86ef12dd212e2dc82f2907b13ec276884a8f3b08044af43d98a9213ec0ca8cdd07b214aa386cd0b07bd0e2632a85d518090806100838912e908061c4879d110e08046da88b5107a065427d843912c6096c2a4870c840310e41c4879d11ee20f44438963032a13ec2a4866d1b8e0b5c45a8cf104011e761c489011036119c27685750a921e72480c389120206546e449018a92365425a88048f3b19b4328868f0f3921363278cf487130e244c083890aea240421c888f0a9a19ac2dc896905e6110c4ab470584b6360a1c4c439197615241c48db514ea1c146eb884d1276230a382c44309da15243358c410b72252c605825b0e0a113e0ca844e98170bcc457494b9072252c0ca8dfc94eb152444a881f110613b422188810f5e101c0c88dbd1b2a0c14250824b10d924062228c0a91e712d453a48338d9a1a3a417c4c50495113e6d9881e871310e465d8c25071223fc4178de68713309421c88f3120215244178cbb071220cc42683630b560c1c2218836871315244178cbb048e0e244a383b119be12d440943898a9232ec417866d0ca2119c1c481950d1e1fa422784431b890e2643b8363071238462218880920310e461288f3105e3852479c8ef105623cc48083630712110c4784c25887232ec6128e1111fe379e423888f048e05c46f34d7d880e037433586330b7235f2678c1d704c20ac415d8cf09c27092470946ef81ba1bba70bc41f0ae5384e25a851e9b8b22044ae8dc5096a1fda708ce110a92309421c8cbb1c2a))) (q (q (ReplayFast.packedGroup 6 0xe642128c3514bd057615981ee811725ec04540d5892e12742a2408b803606ca044c0890432006c0d98089011629a411582808117022410c801b093606d2044c21914a608a4534815f0a1e294c1108a55044e296c0b182ad003a00540078def045229a400d84dd011229941e98d6d07f60352044ca53044229541148a6909be297c1138a5b02c60ab452682a3149e0574530808b011202f422d8427044617ec2db416394a6086c52b8005002a08640af822714b6028c1108a55045229a400d81ef183e13741278a750599057e5298229075229a20aec22914d200141cf89b082930e9426d8372811b011c22b839306161854310866702920de460c84250119052618583ab14be1af41c883b4801b0ea4002823313ee003400b8cad14cd021e05b805880a7001410c821f13ee295a002ca91133600141938ac8800b2c4c5308005072629944fc8b1314c200141c98a6502ca2c8c525400596262984185817d149e2a444cd800514b6058c525808716262984185816914a6052404880ff14c60d3422581f714a20d9452b400596262984185817d000a292c1f9805314c500160b48a531626298418582270009021e5898a61061605a4529805f010e29340ae815f1496001452d430b815e293a0bec481162629840b48a530b22266c527867d069e0d141a68a6714ba298c241845d14d214345898a6102d2294c025814902fa0c2c2d086150c7a18841da837918321094228844914c90c2e17a816914a608843a08a5482fb2c4c530816914a6012c0a4809d14be1af417683b50c4a188c310860d0c2e185418583670442086c52884d114aa295c0be820703d919f604f8091166a0c922c8c48102d2294c0a4809f0b222be4192825705de297c52e806300522ae42cf81c714b219f4533459182d216445294af989022ae40b48a5302920d2c1a08a6714ba071c000802914d2167c286c06100c629542868a5e80a7014c57c8a68964703fc5274b139522266c1a48a9113362b2604880588b23089c2c88a5a8003071c11480008d0f07bc1bb82a30d0d16460b1835d86ba293a0d3c0ad149d05a60b48a91133625ec0d341698e42292c0488a4f02d22b242c842818502296a564c0911951268e24981b48e432a444cd459194ce292c4d18a4f14ae03fc53185df000d0d7607e8a4a834f024404e859082d303fc02c835d14c5014e5318091013a2ae44cd8a4f00a603fc0088a4b14b205a45298285036505a65318ab91336293c07f8a4b02ba293402f81470122014c01a8a51006e052411381751592299c39081c11626069c0b4873696272ae44cd809114c6293c5648a6700b2027c240834914c2146c60d8a5695f302445278ac914ce04244cd8059069206c2564c10913360d3c02c4ab994c604245274a91949e04245318a9107e6292a554c0ab0b3d268e11781b514962aa45308a670936268a554ca4f0bbe2a6e07f8a62952b0e4417683668b0b0d3c533429386922cd460a41b18a2629820abc51514ad00261a48a60800f146c530400582ae012413b800518da1614638800903610016002800705252a4607e8a4e9413293c4cd810914c527e61f88a6293ef02d405149b18436088452b8ca714a9269e28b8a609347144c534497b850a2962140c28114b1016e1768a5d068a016a358c06116a517de28a8a668b8f07140de81c314ce29444cd85170bee2982000c4830d62000400385c6929b293c0a58ca3149923564118a67038230e45284823869e07da246c0170a2614545308a57046232aa243c48d090d1f461a18c368d8315d436047c9881a104c4a646e392f61b8a396cb7f13ce040459141078202041c0848aa887fb0ff42a246cb98163352361c55f07fd1b062bb857911a91afe5988a248d7b1af4589837f14c11af61c0837b14bd1aee00983248d6308a40e380028d5f1abc5d88bc5037e28ba357c6af038e07044fe46af9732073450546a9856e057c15841cf8d52073c4d381c51345073e0e381cf15211aa654d8a9513611a6e5aa81c713c11a660e681c113c509e613c817102da1cb213cc7c902d61cd20f9cd1903e627240e18af883e707cc0e289ba8423208c13c8b970422208c13c8b9713f5173e05b8d4c8b171e943cd87ca8033155c00c42799046072c0e681c1141108460e289f683ef02d402c41f582de313a0cec3cd1b2103ae1d8845e81cf037c319409b8fa22caa047c0d91a25005e36586c30d82005c00684a100ca019c0a380151846106407540178aaa128400b8019883215b200bc019011e026412a80191572003400a80e704f2067418e80170346026a0f9c1c7039e2bb204dc00d011e015403280690422026c35781f513f10676034869915921a6c0b886a8813701a4032821100ce26d44db81f30b9e266a00cc019063a2ae404c808f00d600540068069002e019c2508d2f0e2201540d98c2301360adc6f983ed07e2106412c82e1086203ac63d86db04f206740fb8b971372072c4df41f78d621afc35d858b0d7907d60fb81f515bd2ae62508d6b0d851a8e3518ab89c5f29fc5a2813115892e5e0e381cf039a2e5a50bc06900ce098415b49a582622a020f9c06500d2269450b89a103e6269a50bc1f503ee27ea4fcc06500d2295452881f314ad1c86528847514b91b063608720934b26944fc81f9142d1b0625184ad0d812e8625c8ba0823f) (ReplayFast.packedGroup 6 0x10d4220843b011e25dc4a3896d02da07043218645082e19342dd8673124618ac46181c511c6320c62741c59b9a118c5418980838310046028417124506c60c984b90da9023e0d781b10882070420b840109de023c43641c1882e24320d8c435197606c42758441127e12dc2008df48363151c21a8cbb080213bc0d883ad1b1d06c6277843b0a8e130c40241af886a32ec3c881af082e1db20d7c4190f26151c220877709de1004261873c834f12ac3eb41a18342069c4f281bf16d1069e0e481bd13c506865ab89e103862d520bec03500ad05ee0f2821482f31534609416982d205e434d817b08b62e6a0bdcb9f038e280a0bcc699039a0704509845b141d05a60b48b651772116c5db416982d205e40df8b7708b62f420bcc9f308b6291a0b4c619179d032e4218ce50582032c3e9829482cb0c1c6a341638a5a303a0afc16b01b207f20aec801032620cc136415b89e62e820abc0db1995055600e801301c9053e23484c6829715646978c491b620a3c171848b07dd0526515872c8253037c68b83e0822f13f40378204819f064c40240bd83ca13a2056c5410a760a32044c0e914f9000e056800280b702bc62840178a1214441d284e8801b02cc1048cf680130db4658400180021c82003c42b024500160c381b4800302f4533800114d2003452b8005016e001a002c00114d2003452b83a9017a299c00b8a4f000a028c10c823d047208fc5298a5514b607140bc805b090206bc63885e1043a294428d80090895016e0008a69001a295c05e8a6700b6001a000c0bd14ce000424081b100b702dc1494003843e31b2000c001073a298405e8088800302f453380010006295c0e281cb14a62944029c17b1bad000e00080bd14ce005c00280b5194a23545294001817a299c00b80050002294c0018a57016a3292001c0bd0bed000605e8a6702ae00045328a4f02a20e6c05e8a67002e014c00280b50b36295463586b10b9a0c2c31e8a610692327c1e14001817a299c52780050002053c2468a5a800302f45338157017a299c00b8053000a02d42cd89f714aa08c46358a5b0b9a17e431e800104ee000c525400198d617342fc85c90c2e02d400080050b960afc52682a3025210942178a5f0732016c32f40bd817a29a41a78c370026015a05ec82314ae269c046c35b010d022e01b83568113144c533402985de1f4200ac3bf087a0f0a001c001000a03d41fc827514ca0f440ad85cb054610940948a4c80030004525800f002a266c0018056802b00041ae4003869a2a6c5274001811202f400e80cb019a033c526805f002a022c0008a69046608fc11c823d14ae296c52a8a53034e0a9402583f914ca052452f8223072e3182000c015019e03340008a57045a08bc52a8a5300061724014848118d623544cd81c70922299a014c0150002295c1178a530096022c0658a4d00be022400181630b3a0c2c530823114b608b452a82a5019a0ae4050801d064a0d1c533848311c1000e0658a4d002a000452b823114b608b452a82a5045e294c0bc808b0142022405e801d0bae16cc0ee811709a2134c212837714bd000606780cd0036000452980d501e206da000c5c7034e022c00a80a10196293402f801d07f229941cd80011336000c24084830b0a0c92001c1a701260d9452885150b0a112a000c08b0196293402f8089002a028406780cd003a00041938c2d14ce0fcc19d8a628003000c2cf8001090200a45338bfb14b9022e065816914990056527817d14d2058c0658a4d029602340aa8a5f02fa29a40b28015000a057c05180a50116294c025805f011202f400e801b0b42168c348863f0d62140c52a84d10d0d02360be8a6902be022c52980cb149a017c0668089003a1204241832514ce0fcc1fa832717f60d1c1a78a6314ca2974530808d133505560be8a6907320054002815f014602940ae8a5b0116294c02580cb149a017c0668089017a03c41fa82d314ca0a8c0aa8c61044505f60af8511019a033c24a41698296293a0b2c015000a057c051815d14b6022c529816514d2171c52b8a5905060b841684165802a022c529815f02d2299c06780cd090e14420afc1650116294c0af817d14aa05e41c7809502ba296c02580cb149a017c04480bd074e0e841d48a6514be29a40aa842709a616942da861b054609f402d899b038629643458a5682cb022c529815f02fa29540658a4d019e0e9c1d083a914ca10c452f8a6902aa109c26981650ff9057e185815e82fb057452d817d14b20a0c4a6417d8742032c526805f01120e3c0458a530096168434880bd0036297c0b281ef0546088c0be416594be0e3c02f80890096169430d84d102ca109c0bec3a714c905961c7801d001e0dac1b482ed06f229741898345068228220aec15d0752057406780cd092a05920b4c005038a071c52b89f713350596288815c829305241fe415d802a00140ae80a50616028c0afc39d14c1057653480cb149a054c0458a530096017c044815d02c6168431e80cb149a054c00e8015000a0fe41f98a6514c6056c2268425084e298452f8c87076e30620aec55b090229a40658a4d02a60aec0458a530096033c0668089001e006c2a2846902ba295415c8179054a057c0ec81f102c61ac40d08a510322237a0b1c0cd01960e6c1fa8a6482bf017c04480bd0bb6175c348859d022e)) (q (ReplayFast.packedGroup 6 0x19f42a885630ce217943c888948c3f122c44a867d0aa2158c33885e509161c1422189530fe6064c30f47d98a8e13ac64647d7842a362410b47d5967a2b32245c67d0aea122a3cdc79b0b16064440c47918d6a1e423e8c3b312611f3606d80dd0e911d3e0b5874e8ebf1ad444a422f8ebe05ac6c688f4815b08bc0564349880a0d220a8c52502a105ce057817288f313cc23c45a380be168a11ec54d1ac9052e14b814a838f15240e341c589f207120b1c4ef047905462bd816280b7054402d45838a9a160a0b9c15102e5179e2bc85e6823f37c408f47a99be237e23afc75f02e21e023a7c1710e9d1e86220891e8f27215420288528ef705b422f476d84b61cb23aec5510a9e22e21a0c34107fd1d6e55d8a73134a2d1a3a0c40d12ad1b2e365820e8e5b037c68646df8aa2096c06e840d0dbd02ce05980828de31f4c37847218aea204a378c1b5045e083a0b3c417086a0ffc0b384528dab15e446946cb9b4e084a35ecb2500091ac670e87ec8d470f3420b83ea85970c3c1af803307d50b2601c821681470b2416580a2889b0364226469b966603f45144599841e1664109469987e60a2a33ec4b10cf908ce16082e4815b1574118823301591a4627a8a768d1726546cc46878aea260233ec4bf101519be1708d4a8cd30f1c3868c768ccf037c62645078a0a141c051465f9afe0a52253c54916910e261c484a68c8b100417e85af81ae334a214c5af085118fe27a84f3121118f608c8d7686fb273451d8b6302022c7a0edc1db0c7a0df41bd8a9c8c7b2f9c1c08a9e83bb07744d7837b070226b20edcaa117de0dfc5f440259546009405381da8c5705fc674462582d60b7a310c499198914a625a844886930c1c1a485270a521b9c6a3458986da334228fc40d0c4101fe03f821489af162427984d70a3d188e0668c588c430db46ba461b83ca373c05e460d8aee245421a861b0aee245421b891d1222246448683bb0622183230dc57708662452306c3b10c19186648788371235185e24c85448c1b0c1c4cb41dd83ba26aa2fdc9e7145a116c51445f9881a036c26d45f78aee087a2f0caed137e06fc56f45db9b022a322ebc1a9158d173e0d089d1021203fc4e681bd139d173621283708b9719342f285350d1d129612d84a48b8f096c70a45b789e6128c2db42dd9a860b721a4c4f9069116de2328abc81930f9c06445b58392284223cc465094611e211cc5491ae107ae27184e9047207aa2d9c3b30762231a2d2cba50ad62e9a1b2c36504de14c429b8d6e826720ec3d4413182661a8a096c12d026204bc569412d800204b454541339c5e04cc0968a70897b2e4407b8b1888af115c25e8d53096a1f622d1c05d00c629e22d0c3631b7d072e37881cb14da0e045a0459f8f42091c3e6459d8aee388a2cdc0bd074a33122ccc03b034516462bc88e48b0b16145118517148116162898515143d15fe0808b948ab704045b9452b83ca084a291c091013e0f0a287ccd91841113e22787af0a1b06440c9881e8a07051c21c8ab289fb02e41e144f184e6137e63e81d489b70c1c6d0816489ab135449e84fd1089135627d84f91061086e25a821a896f036425b44d388ca09f2263cd0b04bd130e2618e0310f1130e208840710cd12de68f81f4895731dc2f585bf02da313a252c5511899127e1d88522893b151c69b449585de3362246c16f1a5110be054842e891713ac6fa4487874a0dc2241c0ff13650dde27a837688bb13d443b44578962354a228c4f309ea232a226c16b15991126279821a88630264605843083ff07fc42f44318abe319c365442f86fa0e442bf43fd9a2e097a156c0df1baa0ab21ecc3d901b6036444043d987b21d521fdc77b01b6036443f43f58af20af416d43ef81b2055c29b863287b303743be43d195b234b459342778a8209da1dfcbe317ae145c5f243b7881a249a1dacb0907532e040818a2e874313cc3f1439b8816101c4834393899615ba1b9c373111d0e3e276894686ef13cc49f437392ae36ac3c6436d89f236ea047c443011d032e13280ca86d70dec54a435986b2173a1b4c54d0a550d9e2768e0e86cb152c6ce435d8866370207dc0fb1a450d5e01f8c46828710d4074400782c203140a180068477038c07083d8837308ec0dc4349860e10145df430b9ad215a2157c24105cd01f6157807d1bdd0b8e1a58c3685a712d45c942d1898a1c42166cb910ad62df20abc54b02ad0afe2a484a508ca13e46138e168573037c1f042ad81be04e2149cb83167203f4518429189d2138c11c8510851b010433742838bda2c5a140cdaf19e909f60c98daf0d1d09de14782910476001211fcb6b165a03f4505423d86c613c426a422b88323122111c54b199508862a8821f8a8e320210ec16f0cd1086e0c9821880e700ac184859900e508662a6866d0afa19442f6853508f508262a68d7c815b02b424f420581b203743ae41ff81b203743ad41fd82aa11cc61f8d0083bb28d41be8a3283971bc459d41ad835a072c3f141d9860e219a0e5c1ff035a0c043ea41ad835a07fa0e3c66b0a5a11e20e2c3071c1d070627c84ef130106be5c6837f1515020e01c8082811f10d4220808f038207140d78363083225ba0d7c441011e07140d78435087610644bc8417124a0eb461a897902da24945c68d510bbe27b20e2c419129107066ee808f835e) (q (ReplayFast.packedGroup 6 0x127624e8df4897313e433e838f838e0c1c3fb41f58cfa0e3c27c885f061615e42a381c70afa37d43aa82fd0b82100421a843b19a6220c44480d703e912762008cd2876f071c6fa864503890c2e27c830a871f039c1c784f91742218a1c7c38f01ce1f0c2bc867d09f2071c6fa82fd08021e942d781c4871f039c27c867d038e0c1c3e3436f884a30620e3c547038e149c2928b4885070edc209850c838b1274292853118990706237836e82cf0f340b341b18a92167203ec5790471019e033807c81cf19f40d880e7097207043f48721038a20120e0c283174207041c74283927e1a1c4ba81c58382248a0d8c43f0876158c07384b903621fa439e87f71026037c6e581c5050619520d8c8d30eee24bc4a380df08ce13b40d845638876158c25c40e78b1212e4073836911be019422188e312361fa446781930bcd246e46987f706922012471c4f90fd224dc467892f032624ea46fc0e70b1212e427988df1742201420988e291bf162427984b906d2389447d822491a713e45d040e7887e237c21d8589097213cc07381ff97421fa2073c1ff0af209745d0873d01ce1fda0ffc7c503fe234c0c983071a75237e1b4843b0b1212e421f8e2506ee08965d087c10e7a08943fb458989720da42c4897506ee246c46f85791247104c6fa491b80ca23ec3c68da912ad162625c83770b12237c2bc825d0876255c0738919887e1e322c4c4b906d210fc47d856280cb352c0bd8bd300ca01ec2c486830b36150424c811b199d23ee0f28e2d001e004c21a88790a82365c6674879817a166c1b8483789f2370a31ec91f043d12e644787af10ee12e431e883711120d247084837887e18f233cc30711010c2e4408307081a0c2a31ec88f0bf321dc3d784b90eaa17e4444841302da03ae2b486790c8e03aa2fcc8770eaa223c3d784b90bf210ec440458983ca186c15a8d83074a18f2286c58910f10da61b4850d0fe619f45ef8ba10f451a5e0a88837043d14361b4867d0f5e14340a887f30a8e309c0a8847b0a4e1a5a1b4c7f3111e202c423818f06d210fc47d47418cfa158e4ab87410ac523ee423888f1016063c3f988fb06d325d4209836891f710ec3c6888f0cfa255c3a088fa92230c1c1818910922b0c1c23f490f8eaa01bc43b48398abe03c41e9845283df00e40f7453f8aee20e2167c0a1059d09de29f82768ac703742b1490b86420082484c2c11a21241e022802091f7037c2b1caa71716158a112c55104491c3606f870d1b29127e27a849e91f302d410b48f58aee37d2434c3af1bee21a2471cdf50af21f1246bc575128d07be45a8083012607ba32fc65f056503b66578c8b01d923566f682e10561162620685888bf317e420685270b1120a657889c3037e2b8a2cfc8290b3d045612b811509cd20a6124882885f305fc17c48cb8fea12d44aa48c789ea24c2414c2451051230e13c8b80874313d41d0421d84920872460c4eb12fd2136426866a916709046cf47d1875e1f4230cc8b30c31165e2a48596835f06bc5c348b98d0a19b4317865108fa14cc23283df12b11dbe1d983af0edd22b607a809887831394273846f06e10d7e1af831b078120de293889a866b22b419a81710f091d8e2bb896e8a1315247104335915a1d8a18fc92112160d8c4894099866a3552035cb89171e0cb44f8406988e2126404c806900d50a4618f829089af128c26b43d78cda336c679865107ad0af646d88fb057a22da04ac093012a144204cc5090932137404c8836916b38ac10748b3916625541808305127922ce181830512591d6e601875a915b05b40b588f8914713d4279893c913715246c946678cce279a429c5770af2235a41bc46f00d630ac288436f86de13a2416c57911bd1fce27b84f509e620b229ec53d0a86324a3f1c8c10ac91e4665084fc8ce720dc1ff45c38fe61e421e8c3d10b860cc419b8bdc8b87287c1948a1c87a31f8c51041318262267219cc673102105ce2e18172866b0f4408180fd15690cbe429833906760cbc19a8a348fff1ffc4eb402d948228e452389df005a28f2443c469033921564dc81bd1375214e19c885306620ca4520485394720cdc5fc4837813e316a419c3b3075e1f82411c50305cd0ce619c882306560cb45224823947e0ccc600475b92160ec448b43bd877a32aa098c131037e1d6a3ffcb43065a2cfa30fc3bb0c3d1ff602183128fe71fcc507833117911fce19b83291419005e00b84e480d71394273806b09311fb60d4875a86732ff45fa8339146d16d62da8d271402070c5d345b5977a16d45ce47e3942a2f823c8ca1117960cb45e646678cce2df23c1c2071bc91d7e1ce84fc8e0b02e464a45858b0a292230fc61f0e0a0ce41958a248e0b28bc1968bec8ce71f9c1b187fe8ccf0cb45bc461f97e628a41998be88acf17440ea44db8946119426d448b86f60e0455241c78aca19c4339864d038d105603480650429089612d8666801732f44438cb5044a002a110c48b044210542068413115a10ec45a44158442122c206895d082a122c20982210876154433e85650ce217943af8782882b122c206822108862572110c22109161034457848b08261054110867d087615d4458889b09da087c2a7831d1165088633e857509d60882245c48b0c3e2254382856711591c16245861f0f7e22ec5d084f90882228a30fc61f0916) (ReplayFast.packedGroup 6 0xeec1a88443179619e4447484d887e22242038e10909331240dc8d5b05cd211663c8cee907b2b94574832915cd0e361c683ba8eff08fc5d781bf14591c861838e0903fd17863c780df12b508e611c89848947152439041cb84c2235425141c9886a1dfa0e1c5e110aa07240e18ada8203072c08081dc906b2eb45144827835222723f6c4071255153e2a78b208aff27d42bf8b28820f25c43c087ed116102a603580a913dd02ae220810719a502a61988b86814f029c05580a9133d029e4f780a715150dee5438a8b06f62a222cbc08b159e334a29ac57d0b2e17b429a47ff81ba07023e6c30718511d2e220874a8f97155441e47298cfa15920c7c18f0bcd1c9e306852912391416208840b129d0e961d280db01ba1ca2263c4c70d650aae06882aa8947032c393447d88d211f213bc53b04ed0026282800882cf10ec0b341b1894606c2101c4f7040501a6234806883f70c1c0e041f983f207ec6ef47a781b2376229cc3c70a722aba277c1f705cd1026139818d06c9019e033840889b313bc26c478589e6231a217c7ff01f22c641968b10808f011c21744df89be30f2138c4f3096a064c138847e8ed309f429685288ecf2c1c2b58b14840b08143a3474181b21e12373c4f30a9233f2365c0cb05051af606f81c08cbf098432f461b889e202c423818f111d18660908bb08c17141c6d645db912a19f46064141807203140a080e48b5b06a411f45678ace13cc447456789e61d020f3c88503cd156e03d8212843705f43cf407589e6064c10d853100e9153e2ad89e289db064c12484f319f2159a1a5c5ad0696153c27684f30d2d16b6227834b86961dbc276819f04a20a845d284130b3e04ca1a5c76f0a9e09441508bdb17b20d2c267459f887a157621f81c48a9f19f4276451b8d7a1e2a276c251033e167c09082a11749086610c854e88ef0d1407d439d873a0d1c616438988ea182a11fc23f16d50d366838476821716b4085423f847e282c2768aef020a2f0c1a6838900b113b611f8a0b071231a211fc04d047d0e262768bbb016a0e22276c4ed1782145c28d8bc7178a123c04a44ed816e0e265058b6b047f042411f83f3178509161228191071110b63e6876701b2219a1d2c73101b21e9a1b2c16f0c0a170416f88b31ae507062a5836480cf33040f28d830c36070415a83a51836019a204c1e51b06186c1d2809518361b2a00bccc103ca150400b425381b21ad40b6861883d3152437341e78bb622320b4c0111861048e06582008243113c3e540cb90860984065842d024215742348544824338940658e29086a10dc0a584c9101a067c07481c507f62bac4c781210f95032e16080cb05ce33940f38e2504a610fc650844518de110c0a581e9033e039c204831d033e0b0417380b504c2052c3b484c9185e20540b4897881970b044218e2510360984364812301a6003c00e84ed0abe032a40dcc9b05cd1f2e4048b2f10890ce6073833889570364255476f8ede1f2c12288269027243c40f47c784f212d4117479b8f7638143fd458b8f36162c430818f104d1aee35d80568c9f142c0b681328c7320d46db887a8c6f010c01e87d6884f289c516842713b9144e643832e870713cc426416388ce13ac60481630c6e18e4327861d151a144c1c144d78a02135a241c54d1a7d041e33a8ce881f72754083848301f6272a241c107090626da2e7c5cf0b69077e0ef82148f87028464e47a5923a2444486479f98ba23e402c468981261a22226c8e70ed61134435451196162bea1cfc39f0a210e4e37c83928edf0924123879e88bf05bc22f412d825a2d340968a7b15811da63e98cf1056110c63b78768836b03c43368431036912f625e8b428cdb157c336479384ca359a3bbc57712d11cee0b888608e4315343d546e78a96153443d46bd896a1cea30ccc43027d129e6798533094d0f5e2a483d68847156435e828a88131024211861906221d6c1dd8bf482431524279866b0c9e048442484791ba2206a336c265174504862798549024222e470f830712810dd61388cf482970984160814a85f70bec1ba464588820c4c1f545f9860a16722edc4a3112116be1308cc088fb11bc28743d787ae14b429786e708f90f6e296852f0c1a0f6c25985da8b3b0ecc480458992920c1c4af44b9831222d2090c5490cda194409088910a9212e22b1c30f0d45153e70588948a7f32ec71288d88a1b046c15b428389620a0a25cc66b1562226a24ecc5f05c911de235835687bf1114112438f88b604ca141c225088a0a0c1c780e68507089422183df044a10fc141446b803e3522202c8f70d050f7e073818d19f50a0e3c9855105050ede0cf80e6843f063410f422589620edc22083df09e608921efc3df076e220444484f3086e101447a888287bf10f41dbc4b10bf207141c7c18d08d5071e25884f9038a063434b41c5838a071c49f41c5838e0e3c27a867d038a03643c6438f838e223a0f7c1ef0fad07fe18383de838f071c27981ff10ed087e6608c4b1a9507d606f827308ee366a0e3c1f50cfa0c2c10f867d09f207140e380d705fa10d41c788fb197612721c7c43517be14fc1db421f89f2071c181886d071e087c2a7831d11250e3e2bb843511050c2e33e830b0cfa13e45d0838e83eb12e40fa44ed88d2309225cc4f9174219f40e381c505fa035c25c843511b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf424980fb194604c43c6400d800e15542b684c5011a003401583d9011a312400385550ada1314006802b01d2064c022805900ae05f4048800f15d22b1407a81d8808b023400385550ada1314006802b01d22624294402b832612842cb802b01ae197469a848f0ba20754120844108760eec1ad402b879a13cc19084a10882334c21d864505fa0eec021847f13fe195424785d5140e145c0ea400d8aaa15b426284a1009e18342244007862e0234624824b001a110404081690cba0d3c0db804518920c5c2ab824b001a0f34040802b1946001c64940458072374c61985ce80570c5c0068441049631240468081068610d40aa831b06e205a40db8347069e197421d8327017600ac0ee804502122d845ae838106f501165da848b176500ae2b8808d062e0c9c0068c4908761104040824b069e0d0c1a38169036e10d40aa831b06e202ec32e83d5094200ac03980450e961d5c3b880f90ee501ce4d08109151d011609789db02122d42015c5a316aa029c5b08b4516ba06845af8a7f072200ac17082ed0e322d6c1848073021e011430440bb87aa041c0d480bb02da061408841a99112064c49841118b4627ac4f189d913de267c4f6802b009605d438c82ed02220f120c2c1bf030a2db45408b4716de153c01383f916e906160848a92820f07740df810702122db4540837f16dd041e5e5848b179902ee3a581930ee1020612580678686334a022c04b1bc1003618b824b069e15c4624855701760abc04680e91b6a328c022831704961284033824105c2041c006808100da20a40e181a903c206141528ac3136a042455b41a983d231dc12e85eb0b7e06a44ad878f12fa23cc09f81930212137a0d4c25d035236cc45f4107989203a42ab8db5020e070c0f081e991c206a4269889883c3214442d4107989203a42ab8db5194607a408381c3112607840d4885683c315e444981a90e8a26740df83828387070c4dd41079892155c6da824b020e15e4294406785ce019c62c4107994603a408389bb133a1e240d48758820f328c0748347020d070e57b8109158d041e1a183f908c2041c58d8459021225442eb88a88177023407480bb01f506164de81bf15b902ee18b834f0495019e00d8c79036e070a022cc490ae2061404680e9055e0c5c1258557008a02ec6f8806704160d3c1a183190636070c4268d7703c20ad41588ca302c214f20f0c1e1001a241a105c0670496155c624831b05ce37c46bb87830d520ad42a18ca302c2324a05dc08d062e092c157857101d2011462481850aae0b8416286db04ce31e4235834f068e0c6c34180bb0076082c03c81a31bde0d740bf83cf088d01166248571030a092c0cf804505c2099a022c571033e31240c2824b0aae37c41b680450566328c40d822d04cf0d3c0e1422d994208b44fb80fa808b1504133834f06860c640e18d6d001a01121b6cc4904960ad4651834f01f506160dd818503720ac2157c08d01ae0abc66983d8855f0c5c1a1824a828f051c4b14213856e188c15a4201879a334c24a83fe83b303fc55541d382aa03a41928cd9079a19ca0a3c00f00262cdc07a410195ea2bdc1948af2811b074c04681d9088a051c080800f0aae15b4244882f00ae031c07d4101828e0abc4178443062215c41b682e1073610fc109819f040210e461a810118aa2b3c4114213905e0db40a385710886312410d82131c0e03ea109c2e1042633bc10b439b8ae20db417082af0aae15b441784430622064c48e843f07760e6c62a8acf04360804281439b87a2124c0de85c286db0abc41785570ada0b9c21f8241073610e41b6439b890220bc22184ef05ce10fc12085570ada20bc250839a890320bc221814709de33bc07d4101877603ec690814502010db648f81930bfe12020a3c57106da12140a382e6890b0d4462c41479892328c1b685570ada0abc48f882f0886128412081f7087e0d4421c8cbb07ee12041cd834d180e051a240c54d0942064c48e87d119bd0e6e1cd85050902041408484f089030c443d28b5c87370c445008bb3009e1e921b6c557091215b21adca0713fe145c4fd41018a0a04041cd890486a3033454c42af8aae15b421c827188d2123c60c84e283b3074c046844512fa31242ab856d08861284279819303b222ac45080dd060e1c8429b827083b3110c4ad80dd04b610fc138830712661fb4479408d888a023418b844310fa222c43981d9080e0d420ecc3070aae15b4221808d109212841b6866103b219e41578351887e2222157c2af093d0766045835b087e252c1d88888811b20bc0ec891d009e11142ab856d105e24742218871062221ec1d7840b060228dc046894a83b31114240843f105e110c18883bb098621a41a881d917e912062ab856d105e1114221831110ca1204027840b060a28dc046843f0b3a2222240c44310dd0d4641783790606110c1dd831117e9074e0e98481062f155c18b427b8aa61904242421385c2051c639821283a7092c22184a106a2074c07c843912d2255c21f8e0512e9074e62488bf087e312445b84650d1e194c31788af01ba101c1ee853711e503e60d4825b0aa611940c9868f0c9619542f785d50bda09ec0e980f91b09213600d800f187e35b233cc57105c216d463c8cef18b203ea1a8c84d088a120442485570ada312442c8877035210fc44483b1179a) (ReplayFast.packedGroup 6 0x38c22084350a26039c066c91310d6232448b84ab0ed5031e1e6834d082a110c043831b1aed027e2af809e818b2c3423888870abe03c41f2847d013e157c0b340ab8876110413c80bb06f9027e14a85dd0de1025e1e686c9199e0794062814106ae0852046c617086a025a045c2a10fa6069c35788c2810f1b6c0aa835705920392040c081082e01cc078841f08360d4c1a280790542103c33e876507f62b3203cc55f07a603c41a0807300f210ac3c9407980f2157c1e980f1068202041a98355083e1004039879302c2099400d8125058233940658295046a07b429f80990cfa1eb446588c107de146a040c07301e211da03cc0730f26157c1e980f10682058421d8417086a20e2039c3e901d1019e10b859900f233aa022c1831ab6083a015c093192100562088066800f001c01580450029019e1d9877a802b312400a872b04b61cdc033807308821cc41d284f3087a021c39a401580ce312422083a5002a020404587b50d66178c2208c490f6a096c3f787f108ca1ae435b83790aae15b425084370fd615dc2c1827b0356132c19383c9032e0dd2045c067189210dc04587bb0ff6381421e88028117019c21b8c4900e611041d284f3087a022c12d80871009022e3db8577078e1ee42038156810f101c4c68632810300540338c4908820e9441787db0102102c18287bb098e10dc3fd408180ce312422083a50a9a1ed43f786b309e617b421b86950fd5005600a806700e611041d28b0f010220bc3ed843d0a090206624806700e611041d28015161e02042038437011a10f41e3870d0f710206220809e802b15c40338c490aae15b422083a509420bf400a8081010e10dc045809f8fe21ed43f786b3013716dc2f4408b811602363db825b0e5a101c21e87f88117328c1e386690e1a1eec3d88d3d06ce084c3cb81e50f7d021e2a6872b0e621cdc39c825b0aa6119421b87330aee14e2040c5570ada022c033807301f500560338c490aae15b40398441105e0c8418a803d0fb60e94045848901f6328c1fc8015071a141458d809b0e6901ce22080e880cf155c2b68c4900e6020420887db105e0e8403380d701d2027c1a18435183202ac1d880870e56171c399408781ae05b46ea813f00da06ba033c5570ada01cc04084070fee104403387da810301cc22a85570ada021c41787db07760ecc0408597147e023458a8103171d02361dd8081079a26641d080d70dde1242043c0731892021c04680d701d210d41d083b101571ecc2e387de811b0e841d8872f0f6603644c685d8810f01cc2ab856d1892023404f80ab010e0e9418881ad161d02ae62485570ada01cc1a3808c813f0d1c0e9408d8a9a155c0408999010e0e8403380d71b1e1764395408783a6334c100860f0cea051a040c0e9074a2c52039c0811892021c4a788b70fc21cd406c86b31882153421a8072810f10ec3fb40818fd2155c2b684a118920e8406e808103f61eea040c73d1b2a17a42f586510c5e202c0b2853303fd01160038045087e2012039c6910ff101160158007008a11142218073080e1fda039cc49105e020406e80730f7a201c3f2825b060e3432039cc490872037403984db0f3501ce03987b28103110c3fb4045800e011422287db082211542ab856d08860c440d687dd075a0eec4a54045800e00ac222804501ba0f543ed841118921ecc12d81ad1a1901ce70287de808b1f6c20885570ada12841d683011a5618b4309833c8057001c3d7400d887a2222003cc49011a001c2aa856d098a0034015804503ee321462a8059159e015c0be8597010e0244008800f091201cc44484c301020b9c10b854504d60aa41558a9701361cfa040c3cf01a621b404d85f90e9901ce2b68597159e315421e821b07b2204c000404580e610ec1ec8081009e0114039843b138e102c44040818aaa15b4262886c802b15542b684c518920d4407a868d0122027c00a846080e701142aa856d098a2224039886d009e10444e380ab07b101ce44480450aaa15b42628323092603ec1fc8073009e10442da8a4309fa27c422d8a3e80e701142aa856d01f60fdc6248ca311120c84262874902da01cc261842d15a901ce2208cd30c8a0eec6fb803d025901162aa856d098a19741918493008a21b4444804f082216d427e83b3147d011621d80e8805731242aa856d098a24743a8804f008a00ac0748073082210ec444407381d227c421d816d111100ae62485550ada1314022891d009e01cc01589c680e710442058889087621ea022c91d03ee321402c8acf00ae05f42cb80870126004459e887b107a06cc2058101037a2c02006c0070aaa15b4262808d1892003448e802b008a07dc6428059159e015c0be80870126004441e81b3020206f45808afd06522bfa022c5550ada131448e8321008a122403983cd07fe03ec0a1804f0102010401c843b08820e8c1dd81dd12621f442088a3e8103031c0724073808a03a407d4045805615542b68c49008a03a4039843d189215542b6802b008a03a403984c501d2247424483f906a210dc07a85230102141458d4081929e22c44b08505098d01ce262891d00e60eec3e8804f138901ce19084c507f211846ed80f507a603341ce4045805615542b683cd088210d424882710eee09643d08632805715542b684c518920c8406b8b3d0882334c2cb83130086)) (q (ReplayFast.packedGroup 6 0x1c14e81488067383414f4029853626140ed87e70b5a229200fc01f08e200a2016c1a3030200a60f18046804f20342848982804300840118027005200b42af83cd0c5500b63518443161a0c740fe4029879a157c0118027004200a423582f880530f340138ce7004211043fe80210886197401f40218042110401380230abe0f340148b0d005a00d42218054805b008c0148027161a110c0fe4029863a0086014802700460f34010843b006601c40168443088210d42af82fb038a086c06a83bb08ae1d6c0358bff04220ce2016c071005235e421d8023006e110c2208435038a25144b58335005a0a845bc8b8108ea2d6201bc0710066009c010843b00520f34220844307c6339c0e28d57066a00dc1508b7f089a2e0419d89e68067110401380230abe0f34586844305ee0152010c029004e008c2af83cd006600840088013007208543eb8dcd08e603546c5829512120a82010c0270046157c1e68b0d008600840c380d508e500860218027006600ec020855f052a01cc0138b0d004611cc19183cd0922105401080e1087600a40338079123a11040e288b5086a248418f8bf680cf0eec291875f00cd01e61f2832e80e700cc0138b0d008611b41f2850e8087009c2af82f68083105401383cd07ce1b0c1778cd9161a08ec0394033882a009c2af83cd01e200cc02082f1062600840c4807f00e500ce22180230abe0f340218441006607ba021c027088601c421d80f1082a00a4011855f00f237240728039042e110421a8233038a0bec19a8b7913ce2d645c08a8516f6010c0e6838880f303c42af828518b210d432f4071899e00a60148419004e008c2af83cd0882110c2b68b0d05e2124402ac47305f200ce00884b88053106401380230abe110c669856d161a12240fe40278882009c132826304c2008c02a8033082e1a8c221802901c90156220802704ca098c1308023083200a468a8cd2807b00f452040338882110c1318261004610d43608071034600a4200803300e209840be865d004e10d421d80cd00aa09fc267845707761d6c25e407184c2008c013826303de00fe01f8cd280ab133c30f40438cce1a241de403f8046023a01ec0fd168500b648e88fd12e633fc49e4027805a098c132802705de0082013c263005a009a019c25900a900b61318261004618da014c4430c6e334c60e81ee804f068c20a4023804e11040148023007e150401c8435042e157c0168419187615b413f8657183209c41d38c1b09c500b6014803f0072085c21d83cd005a105c18e831b18de1324165402d804609840148041007e15040718435038a10ec0198013019a30641dd84e307ca30dc1974029886a008c130802708861504220843b1832138c27f802d00860c3c01e8029038a085c00c885311461d6c1208d790a4100b601185410882306427184ff08760984221825919a61a8c20084191af2236401680558cfa07146fa8569031a34cc22e404789ca121c274403b98aa23e402a402d91461d6c22b8d08804f008c1318265004e10540108541005900d618686a2805b242c17a8290804f008c13181a2804700ec0138419082e00b40118b0d110e1a0401a82a1099a069c1da403b804e106420b802d08762c3444384430f3e11bc0238114804f00b4011843b161a11bc23888870886334c220803b01e233a420a81c500420c3c1dd8abf066a053c0d380268077008c1e6843b0886334c586846f08e2157c361847d01020c3c046402d80462c34238802d19a633a4011802d19a60f34221855f082a01c403c830f0c2d00b61158023110e105c016800f01e213340d38057013100b620b822b0196008c21d8b0d08de11c44438071031a068c0be8043088210d401d8443024e00b41038114805b069c26680cb08e2118c2cc84dd09c21f4c46c83bb010e073c0f9802d123a18fc44d402d809e0fc401640878fb616141f9842e80e308ac011843b110e2c3422084710de213340d380e7130a01ac10b8c55042210d43ed87630fce0afc404406b81ce07dc3ad83bb14822c640818b9080470f940114047899a022a013c75b1721008e04f855f161a11c423780c5010e090404b80d708c6221c26883cd03e20d3437884150c2e008c0208033007210ec0718441086a077c10a80ed09ba13840638c3b0ada128463a8071191e23640138047045e09f4028c8890e9e05b43a34047808e01444f781bf16e1014622080510b8602ea028c04b037e267c4fa89d903ba27a411481531a9d011e5a28b5b14fe27845af8b5516c2054c1138046804f168c13c84a3004e2d145ad8b6313c22d7c5aa8b5d16ce2d840a9822706620e645544027814e110413a80a500d601442c6858f07420fe463186070b8a19ac66f80a916ea2db45a38a81004e2dba054c27502ea02c40cd81990cb60dac5c2406b80d60cdc05440a593c627d44f689d913d205d41cc858680e3110413a83d508fa0c9c12a80ab014a0df405d854f0afe08a46a085c918c616542c68051133e07740888070818f07141508335047e2de45ac89e716f62a140df837f0fcd027e2af8b0d018a08ac04f82c7018d021e1e686db0c2e038c04340c788de11c444383cd19e20d3420a8617018e0104019847d099a144c3ed8c8f0d5d027e21d822b018a157c586847108de025c44383cd013e03cc063834d159e133420a86170082) (ReplayFast.packedGroup 6 0xdc338864d0cfa0594293852d00a9043e005867d0a3e044407381110cfa00dc338864d021e063468d8946821f02cc00580370ce219f408886cb119e1b2c3268349021e236c0c6859e81d7002c33e81110a3e23ba059c5790165015601b8671060e20dc2ed400b80160444497400b823e03e408f812d00aa098415180370ce2196431a864d0cfa010c0f880eb0e0e25742338aad06c6136401782ff03ae002c15b83cb1bd103ae08f812d00aa00dc338864d0cfa346c4ae405584c2010c50b84f3006e19c431a864d0cfa1b2c66780eb0872043402a818d00c60d846b0847a825b13cc01b86710a8e1b54324411f8222071a05acc55042e1f5c05a8ce0822b0084021411187be00dc33884370dce018a021c039076e03ec01c828309e6010a087c4f91229041e18080a282072344681887e817b02f411e8dde817b062c6b985bd0b7e3104301827303f20b7a02ac11b03ca015405e84e70ab611a46e341018866018a069c57501a502b60568c7481f710dc03140f98872018a07ac0f50183030445f40f58886223c45f86df12ad03ce2ac856e81e313cc076c4b5018e092453740eb80f605ea072c4f30411038e25a84ec81c30ebc05140d5860a028a069c4eb012d03362b3803a818f064c2e540c58322090a060c67d018209d42a882250aca19c42f286b50f19030613a8225111d02ee18383d681471f6c393886c80c303a403040699a521814034407b80ee01ec2d782610146333c2cd811b093100fe01f84690b3502e63ca8819091a1cfa059c4f3013d02c62b38df4815720cc3ed40a98e822222053c19f0c31027e2a3809e814b07140c685e50a8e192422e8c3d08a1027e63f8036813700dc3f14043808600da04cc4f7031d020634786cd0101025e3198537044500ee01b86710a8e19242bb8062806f025c21d8097004200ec01b40978cfa15a4206888112ae1ca429285290fed023e3fb8529110100de4ba8037108100560bf81a5188a0faa001c0150005016e00a805a811b00542c0408b802a1852043c5b311b5020e64b882b04921e8a040c529032637ea022cb4f008901fe283860b046e386a03cc1930f9901ce69484b509e6064c67c85fc80c7018c4b440719a8a01ae06e862880c7220c40085290a5a14c40ae406182da2b3202fc171129d017643a875300de207200ac0150e3a1b140ad86d8808719c42a38cfc802b005437a804300c21b1c03080710086017c02e816b01b204d42df86031a521ab2030c07100ba0184123820305ae1804312404380e6010c02f806300ba1c3c35580790e1232cc31d85c100d501e603c843b0e2901e602186ab002a01cc02f806300ba1c3c37a86d902de10a41e387090042094c37440738db2005437a807100be10cc38a8cb702de10d42de8709188216e415681f50e3901c602186aa80d7331c36c40698a920302021c43f088a010a033c94f01ba2222021c43900be018c021871480ab01a405e404380ba1c04221870f0e120e1c65f8cb2802b00543918041883a001a01fc1e50809005600a803f0e460104021800708321c22023c41f000d010e0038401199a010c06d8693008e11143684047800e1004031805f0c4e0c0420f86ce8087018c02f879d19650106003840100ba1b5c20c841f0e061bdc06e80410dda052c370804304a61bfc22286a48087018c02e8042808317c4153403f802a1c4c385800708021064444894f01ba333200ac723002a052c003840100be017401f8439086e010420f804702da036c09b85bd188216e46dc83dd0a6e09bc36783010da1011e031805d0d261a7434f80dd00870eb418083e119860e12020c05f00ba22243728d5f0d4d00fe0038043002a052c003841900ba1b4c36e825308721a8200ac6f3000e017c02e8041087200fc4448693083e1b3c06d801519c604f201fc05f00ba0a9c2f985f50c3a16fc66386a7197200fa020c0070082010e20c894e8083001c02082a70be6187465c8419086e1bf2020c00708321b4a01fc4370d3d00ee33e84130ad100e62b0834a806f00dc0f8861a806f19f427d8696806b0b0c17340338a9a363a018c77511da05bc49a401f803e068a016c43b077500a614e8bf2804f0c7421a8021006200cc0168283005211043b1898505fa228c013402d888610d40198037087600a4187830d082e110401083cd005a079443c87a90a8214ec16282b71946114a016c029006e10ec018830f061a110401a802d038900d64b9878b02da22343c5896711ba00d469240378062260c010875d0d0e19f4220863c806710ec0108033006e110c1124037806600c401482fd130a08e444b85310aee00a417e8037013609ba01bc0d908860722019c031005235e4187830d082e11040108033111a228c47e88bd12e605c412d83f511ba00d41dc8633057615dc08f8966806b0364221878a806700cc01b80350eba22c44b8825b0952313406c84430f0100d63ae829f006900de49c889f094a03642218770806b13d4209868a806722240f3873b10e2104c07540318052105c01080070aae0d0c14c857280531a8c01484430cb900a601080331c1a008418e84410d46110c01880b3042a06ec21d8033086a306405981c50052031c05c8c68806700c4220831d0d4610ec20b8007049e1324634835e8063110c22086a30042105c10b80310106024462d81490066))) (q (q (ReplayFast.packedGroup 6 0x601083cd0876110c0218441000210640038019094200542a485770fe61a142be85bf0c0a00142c58153057604cc00d864f05bd00162bb855f1136086423180050a89006e2858247017212dc3d38799021a34e200ac43b00021064003844300420f342af8015008615dc220822f04a21fcc3b78b571322162c4b28132800b157c2a0826106de07aa000c0210696000400d8011079a00842208443010a157c0bf8189026205240218ce5023a00c401d4001888200840988d790292110c2af83cd000a063456b81a5002a31143518401088600840218577088210ec342803b0002191c0d180650151001622080210262110c6bc8149008615dc21d83cd008a0434342803b0b7e00140a3813b0272036402e40058abe01bc01a811d195e04940688a75052a027424b8004806b33940658183006a07b2037c2c1058e0492022c441004204c46bc8149088601bc042871b1752334c20086a30042010c2bb844108761a14323803b008a033408f8065829e1dea022c03b0886010c2bb866b1882110421d80a5008a0192052c11503463372032c43b00ca0294444816d16b900ee2218021088200ea037c441004204c4221814900de00ee01d80a701e901be0108031824200c2022c5770d0a16fc0ca806f1112011406b80a50716158c0a740a7821e0654032c0430aee0192022c13d1ae6044c431884301d500c622080210262110c0a480430aee10ec0188045023e019624181a101ae0292018c1311af205242bb80a700ca09841598843056e0aec0eb81170061019607588db02da03640328c4319b9029e098811314e2179c02e40a585fa1a8c0aa409f833a179a01fc107007d01ee18381b080ef01ec03b409b901a132414e80a680f7111401b809b087e048c0a480a5013e039c05984b502ba0ec40a1831d00f5026e01b802480f7133c1dd8121033e2eda03bc037069500fe0c28dbc806f10fc07c8445014a15dc01f803701660d8c0a48577016615240d585aa807f01dc0a48445016613e403d81e5199e0ad412c82bb007e044401180c1031a368c0bc4077888a01ec08c80630136079423481690b3613a403b85cd08d605ea04dc063021a11140a48037088602cc04d814102c501ee07c81a9006e052422280b309f2050c23280a5025a01ec40681030cc2193454681ab88860502081c1e50206147424f84ff0482156c31041a9828602940a484d7004618b422182f3013501ee1d880a480cb313c09f806500de01ea0d3c43b087e010409741a3822a036408740f7966603dc5be40018002120c02e41a18a9214d20cec1490326008a00bc55f002d058e1e3816281470cfc051419b865a028a027c04f0145066625d80a2832f0cac05141918666028a0c7c40b0145062e1d980a2830f0cdc05141858806028a093c4c1014504962128124823b10940934063823a018a01fc289007d060e06581ca830313cc70941698512182a0b3c557072505962a4838282c313cc331415d895a09120adc4f30291055e25980a282ab0c0c05141538266162c6d2850a82a303a41178b3d15a9053e1d680a282231c5c011410384d21432018c03105b6044205ec16f0179002e00581028293002c4c140a78016029a054c00b01510176005805c8063002c018414780160cd20a1c00b1309048600581208283002c2c4413780161d6a09ac00b0b2104c600584d4825f002c1fd412d80161c9208fc00b1061045600588748223002c476410f80161dd207ac00b0e8503ae005885c81cf002c40a40cd801620fa060c00b120502ce00589488163002c47240a5801625e204fc00b1189026e005895e80f7002c46640658016209202ac00b11a10116005881c8077002c3a9403980161fd201bc00b112a00dc4c38529130500de0058810804b002c42740238016225a00bc2610a89002e00b800b105a008c01d80550a8e12fc04d8671088a0ddc3244017802e0094128819f004611140734025807600dc00f85610992005c02a819f053a386200fc183036e06e440b4017813e0794011812b007601542b0880d099210e404d86770ba600e4032801714d6156c00f4017831a07940f884d10482093410681d103aa005c170802517a900e62b0803b0016132401b804500aa0a6c4be84af117d00de04f803b004600dc50b80cb0872079403d852b1b8e1f0c22283c0806f032c01c40238016030405280eb013e002c01b80230ce2179405881c5031a02ca058c09f014a008c33e803b001615840748b3d09922c2406682a10802032c05840cd80162cf40748b1d087a1f22052c0a508820da2052c055097e00ec04d86710bca002c4478b3d0c3609ca01dc03b001603d201dc0a5019a043c12c80370ce21794088803b08ba09b40c6855c822310cc052410f887a02960668259006e19c42f28055021e0294010800b088a0dca058c00b105a02c2087c00b108e37ac44740eb8016223a052c0cd04c2002c01b8671105a02942a386490886159a066c09f08d22b440ce80cc81672cf4139401d8036003c00e81b4813f088401b867100161f644c040558016202a021c43500c5002e0058443044a0454005c4b109e60c2c00582250222229c2a884390bee018a005c67d0016147c02a810f0166002c01b867b0c0a19c433e811109e6233c07582611696010c10f815080ab002c088805511ae044448f809e80ab) (ReplayFast.packedGroup 6 0x10619280011b0d00fe5be80411452042401f869a80832df40208bf101fe04145998b07018600043c34041800a107c5be8acf160e041407b803f87e62fc201ac04f004a28ba019c033006900ee003819f0c36020c1288992806f001c0cf861b010609445d34033806600fc39e4033800e001401980410f96203c3d780df006e20143e7854d10160a04279803b089e06343f483650d2a03ea020c0070f5e037c01b88050f9e061402087e901f615dc12f80bd0c621e8c2f6840880830614083814f0572304422f403f806e201422280f90fd2010427a803e8083001422287e901f200cc3e5880f00f6202a019c007080200dc40283d50f9e1ebc0b8803300d601042fe85191ab901060038005080200dc40283d50f9e1ebc3ff81710066009c20f819a806f00dc3f4880b0f5e10fc0204037901600dc3d740418e7a00d401dc4f9060e1af201bc0010fee10f407d88050aee039201ac0010fed00ce03887f68063253c06a894f1112019c0c78d0c805b00044a7888912ea03540ab80cf1851002e09384f50015006e002804f006227042b589c68033255c00c894f020215dc0474019800e13cc478816f0fee01a425a821d0aee0ec407d892e802b001c478888100e61fda003c005003600b400a8001008e00640038639088a03a459e803a803300140168047006a064c003c005005a049c00a80010082253c0c58019000e15ac0278033176e177c5024033800a00b40938015000201044a7818b00320a5c003856b108a31e40be80370a4622b200dc005005a00540008041129e0064003856b006a006c4948193096a011c0c583bb006e05f45db401b800a011c002802d006612d400a80010082253c1d88007003215ac1dd8311003500ce00a8064805b001400a800100821fbc0198047005900ce0008033088a0e92019c005008e001400a8001003201044a787ef09e600d4003856b0802062c0168157088a03a4398898f0065005601a801501ba0014298852f006a35ec0034015806a03740028019052e012c27b84f3002a20840028007006a100426380fb0fe500560028007080200d427584f509e6015426380fb0082001427983a1008e005202ac00500320a5c01a80070802015407d83fd04be18c42f6826f04e609640c688bb113219bc6604055800a006414b889e809700140038401012e00d201dc0050032001c2b5821b006100b60028019000e15ac00083bb062202ac0d6815717f100561dd8015000a0064003856b024e00dc5678b18803300140b3800505a2000401d805b005a00643fb402d800a00b401d805d05a2012c02a805b000203a458380e100c6018439a843d0e5d018e00282d100ba012c01d8055005a00040748b0701c21f7421e894e80c3001401a80070802035409487c480bb001402d803b05a200b401a8007080200040a5873d0fee1f0406a876c80b7001401d805b0dd6200a02dc02d00761cdc00087ef006a037c016800100c100ee02d8005007600141688063009600d40c9805d00ca01dc0c586eb000a20b401a80070802025c46d878507fa03ea03bc0050e2200b40038401000203a43b340658002255a02ec035032600b402e4063805a00d4031819300ba00d4031819300c901be375800480cb0014000814b006a001c20082e905ca0b1430d89570e3e093c069807f1301018e002805b00770b44016800101d22b840be803a80b700040168035167a016c296808080bb000459e405b800200b401a8529167901560d3802d006a0004358404b800a1bac002852300960ba424e8d2f0cca02dc1e183bb0f2202d400484ca809700140168001000e0fcc044403b809e270201cc3b11bfd00b6222802d087e0eec21f82e9088a00e40168665007602ac5148b7d01fa2ccc00283f3000d00ee1748039005a199401d804f145100ee00282e9088a00e40168665031a090401a8001000e347425080f9009e137c1f883f306de021c53e8427023633ba01cc005087e00b40008d1d0942001c1748055088a0eec172823102560b541f883f300c6361c01d82e31346012c0558038809708fc02583bb0efe20d4149804f0452279c02d817280ab0154016821a80ab0b94174823118a600b422282e90e0a00140008311006a001c20e83f100aa06b4027805d0bf620ea031c005000e017e1f98a7c80bb0c445d589fd009e06b202ac19f17562de45f4838f17d501060208004808b066437d401989e603541ed8018806b0014003841d008e22240c587af000a001c023804f006a0004200888f11020354279803d8146335c3084035800a011c01a403b8002380201cc005059a1a6c2b5803c806f013c0938a40806b055c09387aa8063013c09389c8805b011c002402980c60aca013c0dd00d6042a012c00509423714093402391e205bc398402180be23c2005c0e11a090016000802300160014058400b8016056c0978d028017002c01280370042009c0ad809e804f002c06e80388017009421f803702b6340c46d800b026a101c04b4025800a009407380990161008606e80548033061406a8157094d001603b80050046039c3b48148800b04bc000c0050032115c0008019000a10ec22081368003110400080190059000600080050032133a00dc15517f10006002800100510066013800500020c7404d40158316038449840058832001c00082991875)) (q (ReplayFast.packedGroup 6 0x35403d8003001a021c06f8768801f000403884f3000e1284006819308fe19542f68dfd010900260008071000e1284042800901aa003471380328013000400384a1010a000c006807b006601e40404003801e01c4000800d001e000c4ab897501ba101c00b806b0af617f401040038006003c48c4003800200cc124812b000e000c00c800d01be003c004801f018500460c7804f0049003e006807500650036019888f000e0034007807b0076186c0b28892801f004c06a807f001a003c0038003094200dc30d881f02c2061c008401380022202006c00d000e004c03d807f112611e432a864d0c0a19840c084ff0a02225416c82bb1b0601f442f400d800222041838877002a00342228754802b15dc07d400d80fe01a40b7800c8027000400980d51101004e00084f31102001c00184a1009e063c009821b008e28da009c001110203a41ec898d094d00460cc80451ab20312002c0010009001e0008007003a0374042805500ce05c4009400780220154444800702e201fa003c0011102001c013807e800f000402a854b0056005415d801d04c20ac40148577006601fc01681e5103e13dc003402d8056005415d82610052015444484070566043444a8445111e168443b402b80020f6400e40278066217c2bc8069111d0056000801d00aa2224013804b00a20e9406d84070196092400a818b013e0b4c061402780020154444888100fe00cc2038249002a11141d88876803b019400e807f013200b40158033009e049c0138acf13e500b6200809c805700740b880551111009e1248127003607dc581402582d6009a010c20900d6010a00ec01d00aa000401982490ed225d46ae85fd12ae01ac00fc40712e90076019876900e1005e04b852f0a62343a00ac17105ba3322001c0730005004e00a895680230184001400f848e09243ca400981d20334004807702d6262c6f1800f087a1172007c16b05be17f42dd813f00da17940af8273031a10f448f817b08a10026074816b1595001e6448066800701bc001400580321df2001c005000e000c0518009011e01ec07480a700c600941d44009800a001c0518401001e128400080e9014e002400d804f09e6019c4f3818b003a0082007c005000e00d400080a6800b0244052800f000a001c001801101360a3c132828b01460a4c53e80c90d7e124c2078191032e145401f80ad1435003e002800f00221a64051400f8936000a002c0a3013e02240088005001e001c02f80a2801f000c003800f07da028a007c489092600fc008809b18ca0a1c22280ab011619fa003c003000e110c00780a3016216c462b85df159e00fc2228017160a2bec06980b50105003e008807b0009001e051809f000d00260748058800f028c0098359001e01640018013075602dc1e1800f0776002402680a3080215240ab84f3003a253c4258ced09e602144a7804b01da001a00ec0d50079004e01f800101d2062c444894f00ce036401840038022028c000809f0026000c2258c3900a602dc04a866d007e1e1c0c580670a21000e02d8011003a2704051809f04ea0fcc1f8825713a628b45138049017e056407783970b52007c3af802b073e286c4f380031461007e02d80a3013e0fc4016401d8022004c000801d19dd005e03383bb003e00fc06e80388027016c05183f107da0fcc04f801104ee005c0508093182e004413a8041064a004c1758057144a274c51689c1005e01240ac80bf01de169c046817502ee08fc3e98a18814327f404986ba80b700cc02d80a2805b17ec01640938022028406080b880230044048c3f30145016605987d48087190c6ae8519199100c60598acc803f0eec6fb803e8023028c04f806f0122222400887b904b600c4401401180de0244021801f03ee01640be8057159e024c00884430366019c6b1401f819e007c02180d1088a022e03b81f1007e028c027803514fa274c4f3828d009205340578a250926123c11f8293072a08a40458593193205144d440d1819e00fc0378091008611140278a1b01c2020a018c0010061033e0378089008502d61dd80d08123028c04f804300de062c01f8089888a0eea00fc0a3013e01bc05a83bb007e022411f81b91ab634c400f8090816b11140214091807e062c05a83be8113038406b818b104e24ca021c0010111003e051808f18aa2b3c02c80570bbe010c048800f007e379c3718441019d0226052808880c72c240318acc814f03a41d280a715990226037808881b3035427981c08113028c06c8067031600fc2ef808881b3028c0748acd0166008406a8b0518ae0222041c7e10492020a06bc0ab077600fa069c107029e253a068c18b007d033e0c58430819b152c2a6804a804701ec0324007800e008a010c0070041032e00382048187001c0a8400581e60012056c0070159030600382ce817b1f2c0024051800e014205cc423000902d600382bc8167001c11740b19a3a0012054c5a50009029e0038278814b1be400240a38ae2001204fc41f000902762b680048137156400240998aae0012047c4210009021e0038760810b001c4784083800e23a2040c00711d501fe003886280f713140024077800e0942039c56b000901c600388fe80cb092c0024063800e1f1a030c0070531017600c877880b7001420f804e80ab35ac002404b80321d32023c4450621) (q (ReplayFast.packedGroup 3 0x2406385fd021234a2005c00b013e0012005c009000a00cc05e800d0006038c4be4005800a002c2bb80f88017003c0198005001a00242a6800b088a24fa007c00d0a5200ca000c0010bc1001e000895a800b001c0028032800f0004003800d00ba2cf40078771020e13d40e0400f800201740068009002200ca003c001001e00cc0048249002600540038b3d01d2086c00d4007800e01dc0cf850b01510056000800f031e0172009c0010012003c019805d00220032007c43d000e128400680090066064c0078001129e062c0784005800a00340c980070942003e06a8c28801300cc00484450002001c0388085001e) (ReplayFast.packedGroup 1 0x2802300060034004897d000e002c00084f3002d002e006800912fa001c27980330326111405d8942801325f40058033001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18585 : (runProg 6 (evenMask 217) (s18585,get4 s18585 0) p18585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h99 h107 h110 h114 h120 h127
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s18585 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1098 u30 30),Z6802,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2242,Z7844,Z2242,Z2242⟩,Z3617⟩,⟨⟨Z294,(R (R (R Z5381 u63 63) u90 90) u127 127),Z294,Z294⟩,⟨Z1372,(R Z6933 u80 80),Z1372,Z1372⟩,Z2613,Z3874⟩,⟨⟨(R u12 Z555 12),(R (R Z5649 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1723,Z7124,Z1723,Z1723⟩,(R u56 Z2826 56),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,(R (R Z7451 u28 28) u80 80),Z1937,Z1937⟩,Z3319,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5216 u114 114),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1141 7),Z6835,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2282,Z3689⟩,⟨⟨(R u71 Z332 71),Z5459,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6996 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2666,Z4083⟩,⟨⟨Z646,Z5703,Z646,Z646⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z7189 u80 80),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R (R u56 Z2902 56) u64 64),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6717,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7499,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3386,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5297 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,Z6876,Z1182,Z1182⟩,(R u126 (R u110 Z2391 110) 126),Z3757⟩,⟨⟨(R u1 Z392 1),(R (R Z5502 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1580,Z7063,Z1580,Z1580⟩,(R u56 Z2685 56),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨Z683,Z5745,Z683,Z683⟩,⟨(R u99 Z1846 99),Z7278,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u121 Z2962 121),(R Z4931 u114 114)⟩,⟨⟨Z974,(R Z6738 u28 28),Z974,Z974⟩,⟨(R Z2080 u120 120),(R Z7592 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3458,(R (R (R Z5101 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5346 u90 90) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z6896,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2505 u80 80) u128 128),Z3827⟩,⟨⟨Z473,(R (R Z5580 u63 63) u127 127),Z473,Z473⟩,⟨Z1637,(R Z7085 u28 28),Z1637,Z1637⟩,Z2764,Z4339⟩,⟨⟨(R u71 Z746 71),(R Z5817 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z7406 u80 80),Z1871,Z1871⟩,Z3071,Z4986⟩,⟨⟨Z1054,(R Z6779 u80 80),Z1054,Z1054⟩,⟨(R Z2162 u46 46),Z7723,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3547,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5181 u84 84) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z6807,Z1105,Z1105⟩,Z2256,Z3632⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1386,(R Z6940 u80 80),Z1386,Z1386⟩,(R u99 Z2642 99),Z3878⟩,⟨⟨(R u12 Z564 12),(R Z5657 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1734,(R Z7135 u28 28),Z1734,Z1734⟩,(R (R Z2872 u120 120) u127 127),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z5959,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R Z7464 u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3335,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5245,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R Z6843 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2320 u46 46),Z3708⟩,⟨⟨(R u7 Z338 7),(R Z5467 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1484,(R Z7038 u80 80),Z1484,Z1484⟩,(R u56 Z2671 56),Z4096⟩,⟨⟨Z651,(R Z5711 u114 114),Z651,Z651⟩,⟨Z1829,(R Z7201 u80 80),Z1829,Z1829⟩,(R u57 Z2940 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z926,(R Z6721 u28 28),Z926,Z926⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7520,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3425,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5305,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 Z1200 56),Z6883,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R Z2423 u43 43),Z3763⟩,⟨⟨(R u65 Z422 65),Z5530,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1590,(R Z7070 u80 80),Z1590,Z1590⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4208⟩,⟨⟨Z705,(R (R Z5752 u63 63) u127 127),Z705,Z705⟩,⟨(R u99 Z1851 99),(R Z7295 u80 80),(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4940 u90 90)⟩,⟨⟨Z982,Z6746,Z982,Z982⟩,⟨(R u57 Z2100 57),Z7607,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3500,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5356 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1280 121),Z6900,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2544 121),Z3832⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5601,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z7091,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u12 Z769 12),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1895,(R Z7412 u80 80),Z1895,Z1895⟩,(R (R Z3097 u28 28) u64 64),Z4995⟩,⟨⟨Z1067,(R Z6784 u80 80),Z1067,Z1067⟩,⟨(R u110 Z2180 110),(R Z7743 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3568,(R (R (R Z5147 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5188 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u118 118),Z6814,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u12 Z2260 12),Z3653⟩,⟨⟨(R u71 Z320 71),(R Z5410 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,Z6960,Z1391,Z1391⟩,(R u99 Z2647 99),Z4056⟩,⟨⟨Z606,(R (R Z5671 u63 63) u127 127),Z606,Z606⟩,⟨(R Z1759 u114 114),Z7150,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z877,(R Z6305 u80 80),Z877,Z877⟩,⟨(R u7 Z1981 7),(R Z7481 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3353,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5266,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),(R Z6847 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2347 u125 125),Z3715⟩,⟨⟨(R u71 Z361 71),(R Z5488 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7044,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u56 Z2677 56),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z657,(R Z5732 u114 114),Z657,Z657⟩,⟨Z1833,(R Z7249 u28 28),Z1833,Z1833⟩,(R u57 Z2944 57),(R Z4911 u84 84)⟩,⟨⟨Z943,Z6729,Z943,Z943⟩,⟨(R u56 Z2044 56),(R Z7529 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3441,(R Z5088 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5313 u90 90),Z164,Z164⟩,⟨(R (R Z1230 u84 84) u120 120),Z6887,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u107 Z2440 107),Z3780⟩,⟨⟨(R u65 Z430 65),Z5549,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1604 u127 127),(R Z7076 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2719,(R Z4271 u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5774 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1856,Z7316,Z1856,Z1856⟩,(R u57 Z3022 57),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R Z992 u28 28),Z6753,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7630,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3509,(R Z5127 u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5367 u90 90) u114 114),Z268,Z268⟩,⟨(R Z1312 u28 28),Z6918,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u121 Z2551 121),Z3859⟩,⟨⟨(R u107 Z535 107),(R (R Z5616 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1694 65),Z7098,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2781 62),Z4396⟩,⟨⟨(R u12 Z777 12),(R Z5838 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1919,(R Z7418 u80 80),Z1919,Z1919⟩,(R (R Z3120 u122 122) u128 128),(R Z5006 u114 114)⟩,⟨⟨Z1076,(R Z6789 u80 80),Z1076,Z1076⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z7759 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3593,(R Z5152 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5195 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R Z6819 u28 28),Z1129,Z1129⟩,(R u107 Z2271 107),Z3665⟩,⟨⟨(R u71 Z325 71),(R Z5425 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6988,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u99 Z2656 99),Z4068⟩,⟨⟨Z628,(R (R Z5692 u63 63) u127 127),Z628,Z628⟩,⟨(R u107 (R u99 Z1793 99) 107),Z7165,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R u56 Z2894 56),(R Z4676 u114 114)⟩,⟨⟨Z885,Z6675,Z885,Z885⟩,⟨(R u7 Z1993 7),(R Z7491 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3380,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5291 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6861,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 (R u110 Z2384 110) 126),Z3738⟩,⟨⟨(R u71 Z370 71),(R Z5494 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1499 u125 125),Z7054,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2681,(R Z4151 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5738 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1837,(R Z7256 u28 28),Z1837,Z1837⟩,(R u57 Z2948 57),(R Z4916 u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6734,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2069,Z7564,Z2069,Z2069⟩,Z3451,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1235,(R Z6891 u28 28),Z1235,Z1235⟩,Z2461,Z3803⟩,⟨⟨(R u12 Z452 12),(R (R Z5565 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7080 u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2744,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u7 Z723 7),Z5781,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1862,(R (R Z7401 u28 28) u80 80),Z1862,Z1862⟩,(R u121 Z3048 121),(R Z4960 u114 114)⟩,⟨⟨Z1044,(R Z6764 u80 80),Z1044,Z1044⟩,⟨Z2151,(R Z7693 u28 28),Z2151,Z2151⟩,Z3521,(R Z5136 u84 84)⟩⟩,⟨⟨⟨Z289,(R Z5375 u90 90),Z289,Z289⟩,⟨(R Z1364 u28 28),Z6926,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2581,Z3863⟩,⟨⟨(R u12 Z548 12),Z5636,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7105,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u62 Z2789 62),Z4484⟩,⟨⟨(R u1 Z823 1),(R (R Z5852 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R (R Z7445 u28 28) u80 80),Z1924,Z1924⟩,(R u62 (R u57 Z3131 57) 62),(R Z5015 u114 114)⟩,⟨⟨Z1088,Z6794,Z1088,Z1088⟩,⟨(R u107 (R u99 Z2233 99) 107),Z7810,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3610,(R Z5165 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5172 u84 84) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1100 u30 30),Z6803,(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2253,Z3618⟩,⟨⟨Z295,(R (R (R Z5396 u63 63) u90 90) u127 127),Z295,Z295⟩,⟨Z1373,(R Z6934 u80 80),Z1373,Z1373⟩,Z2620,Z3875⟩,⟨⟨(R u12 Z557 12),(R (R Z5652 u63 63) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1724,Z7126,Z1724,Z1724⟩,(R Z2851 u63 63),Z4559⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),(R (R Z7452 u28 28) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3321,Z5038⟩⟩,⟨⟨⟨Z35,(R Z5229 u114 114),Z35,Z35⟩,⟨(R u7 Z1143 7),Z6837,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2294 u76 76),Z3690⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5460,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1447,(R Z6999 u28 28),Z1447,Z1447⟩,(R u56 Z2667 56),Z4084⟩,⟨⟨Z647,(R (R Z5704 u63 63) u127 127),Z647,Z647⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z7192 u28 28) u80 80),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,(R (R u56 Z2904 56) u64 64),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6718,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2018 71),Z7508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5299 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z6878,Z1193,Z1193⟩,(R u126 (R u110 Z2393 110) 126),Z3759⟩,⟨⟨(R u65 Z415 65),(R (R Z5505 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1581,Z7064,Z1581,Z1581⟩,Z2686,(R Z4184 u84 84)⟩,⟨⟨(R u110 Z685 110),(R (R Z5746 u63 63) u127 127),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u99 Z1847 99),Z7285,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u121 Z2963 121),Z4935⟩,⟨⟨Z976,Z6739,Z976,Z976⟩,⟨(R Z2081 u120 120),(R Z7593 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3469,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z6897,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2507,Z3828⟩,⟨⟨Z484,(R (R Z5583 u63 63) u127 127),Z484,Z484⟩,⟨(R (R Z1654 u94 94) u128 128),Z7086,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2766 u118 118) u125 125),Z4340⟩,⟨⟨(R u71 Z748 71),Z5819,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,(R Z7407 u80 80),Z1879,Z1879⟩,(R Z3092 u64 64),Z4989⟩,⟨⟨Z1056,(R Z6780 u80 80),Z1056,Z1056⟩,⟨(R u110 Z2173 110),(R Z7736 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3563,(R (R Z5142 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R Z6808 u28 28),Z1108,Z1108⟩,(R u12 Z2257 12),Z3633⟩,⟨⟨(R u7 Z316 7),(R (R Z5403 u90 90) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1388,(R Z6941 u80 80),Z1388,Z1388⟩,Z2643,Z3879⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5661,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1735,(R Z7136 u28 28),Z1735,Z1735⟩,(R (R Z2873 u120 120) u127 127),Z4623⟩,⟨⟨(R u65 Z856 65),(R Z6111 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u46 46),(R Z7465 u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3337,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5246 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z6844 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u110 Z2325 110),Z3710⟩,⟨⟨(R u7 Z341 7),Z5468,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1485,Z7039,Z1485,Z1485⟩,(R u56 Z2672 56),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z652,Z5712,Z652,Z652⟩,⟨Z1830,Z7211,Z1830,Z1830⟩,(R u57 Z2941 57),(R Z4906 u84 84)⟩,⟨⟨Z932,Z6723,Z932,Z932⟩,⟨Z2030,(R Z7523 u28 28),Z2030,Z2030⟩,Z3427,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,Z6884,Z1203,Z1203⟩,(R Z2425 u63 63),Z3775⟩,⟨⟨(R u65 Z424 65),(R Z5536 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1591,(R Z7071 u80 80),Z1591,Z1591⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z4256 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z5767 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1852 99),(R (R Z7297 u28 28) u80 80),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4941 u90 90)⟩,⟨⟨Z983,(R Z6749 u80 80),Z983,Z983⟩,⟨(R u57 Z2102 57),Z7608,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3501,(R (R Z5121 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5361 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1282 u90 90),Z6909,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5603,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1659,Z7093,Z1659,Z1659⟩,(R u62 (R u56 Z2774 56) 62),Z4376⟩,⟨⟨(R u12 Z770 12),Z5833,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1897,(R (R Z7413 u28 28) u80 80),Z1897,Z1897⟩,Z3117,Z5000⟩,⟨⟨Z1070,(R Z6785 u80 80),Z1070,Z1070⟩,⟨(R Z2186 u122 122),(R Z7745 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3569,(R Z5149 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6815,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u12 Z2261 12),Z3656⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,Z6967,Z1392,Z1392⟩,(R u99 Z2649 99),(R Z4059 u90 90)⟩,⟨⟨Z609,Z5685,Z609,Z609⟩,⟨(R Z1761 u114 114),Z7158,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u56 Z2884 56),Z4667⟩,⟨⟨Z879,Z6359,Z879,Z879⟩,⟨(R u7 Z1986 7),(R Z7484 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3372,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5267 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),Z6857,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 (R u110 Z2377 110) 126),Z3733⟩,⟨⟨(R u71 Z363 71),Z5489,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7049,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u56 Z2678 56),(R Z4136 u84 84)⟩,⟨⟨Z663,Z5733,Z663,Z663⟩,⟨Z1834,(R Z7252 u28 28),Z1834,Z1834⟩,(R u57 Z2945 57),(R Z4913 u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6731,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u56 Z2047 56),Z7542,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3443,(R Z5091 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z5317 u90 90),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6888,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R Z2451 u127 127),Z3782⟩,⟨⟨(R u65 Z431 65),(R (R Z5550 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1605 u127 127),(R Z7077 u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2735,(R Z4275 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5775 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1858,Z7328,Z1858,Z1858⟩,(R u57 Z3033 57),(R Z4950 u90 90)⟩,⟨⟨(R Z994 u28 28),(R Z6754 u28 28),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7639,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3512,(R Z5128 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5368 u90 90),Z269,Z269⟩,⟨(R (R Z1314 u28 28) u30 30),Z6919,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2556 u114 114),Z3860⟩,⟨⟨(R u107 Z538 107),(R (R Z5631 u63 63) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1695 65),Z7099,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 (R u56 Z2783 56) 62),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z782,(R Z5841 u114 114),Z782,Z782⟩,⟨Z1920,(R Z7419 u80 80),Z1920,Z1920⟩,(R Z3121 u122 122),Z5007⟩,⟨⟨Z1077,(R Z6791 u80 80),Z1077,Z1077⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z7761 u28 28),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3594,(R Z5153 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5201 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),(R Z6829 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2273 107),Z3670⟩,⟨⟨(R u71 Z326 71),Z5447,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6990,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u99 Z2658 99),Z4072⟩,⟨⟨Z631,(R Z5696 u114 114),Z631,Z631⟩,⟨(R u107 (R u99 Z1796 99) 107),Z7167,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,(R u56 Z2897 56),(R Z4688 u114 114)⟩,⟨⟨Z887,Z6713,Z887,Z887⟩,⟨(R u7 Z1997 7),Z7496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3382,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5292 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),Z6869,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 (R u110 Z2386 110) 126),Z3741⟩,⟨⟨(R Z386 u80 80),(R Z5495 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1553,Z7055,Z1553,Z1553⟩,Z2682,(R Z4152 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5739 u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1838,Z7266,Z1838,Z1838⟩,(R u121 Z2955 121),(R Z4919 u84 84)⟩,⟨⟨(R Z969 u67 67),Z6735,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z2077 u120 120),(R Z7578 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3452,(R (R Z5096 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z5335 u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),Z6892,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2463,Z3806⟩,⟨⟨(R u12 Z453 12),(R (R Z5571 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7082,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2757,Z4316⟩,⟨⟨(R u7 Z725 7),(R (R Z5782 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1863,(R Z7402 u80 80),Z1863,Z1863⟩,(R u121 (R u107 Z3058 107) 121),Z4969⟩,⟨⟨Z1046,Z6765,Z1046,Z1046⟩,⟨(R Z2157 u46 46),(R Z7695 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3522,(R (R (R Z5137 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5376 u90 90) u114 114),Z290,Z290⟩,⟨(R Z1365 u28 28),Z6927,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2582,Z3864⟩,⟨⟨(R u12 Z550 12),(R (R Z5637 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1704 65),(R Z7118 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2790 62),(R Z4492 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5855 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R (R Z7447 u28 28) u80 80),Z1925,Z1925⟩,(R u62 Z3181 62),Z5019⟩,⟨⟨Z1089,Z6795,Z1089,Z1089⟩,⟨(R u107 Z2234 107),Z7812,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3613,(R (R Z5166 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1101 u30 30),Z6804,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2254,Z3619⟩,⟨⟨Z298,(R (R Z5397 u90 90) u114 114),Z298,Z298⟩,⟨Z1375,(R (R Z6936 u28 28) u80 80),Z1375,Z1375⟩,(R Z2637 u35 35),Z3876⟩,⟨⟨(R u12 Z559 12),Z5653,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1726,(R Z7129 u28 28),Z1726,Z1726⟩,Z2863,Z4564⟩,⟨⟨(R u65 Z851 65),(R (R Z5868 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1946 u46 46),(R Z7455 u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3322,Z5040⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5233,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z6840 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2295,Z3691⟩,⟨⟨Z334,Z5462,Z334,Z334⟩,⟨Z1461,Z7023,Z1461,Z1461⟩,Z2669,Z4091⟩,⟨⟨Z649,(R (R Z5707 u63 63) u127 127),Z649,Z649⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7198 u80 80),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z2938 57),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z6719,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2019 71),(R Z7512 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5301 u114 114),Z87,Z87⟩,⟨(R u56 Z1195 56),Z6879,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u126 (R u110 Z2394 110) 126),Z3760⟩,⟨⟨(R u65 Z418 65),(R (R Z5508 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1582,(R Z7068 u80 80),Z1582,Z1582⟩,Z2700,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u110 Z696 110),Z5748,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u99 Z1848 99),(R Z7293 u80 80),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4937 u90 90)⟩,⟨⟨Z977,Z6743,Z977,Z977⟩,⟨(R Z2082 u120 120),(R Z7595 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3489,(R (R (R Z5114 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5352 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z6898,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2509 57),Z3829⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5586 u63 63) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z7087,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R (R Z2767 u118 118) u125 125),Z4343⟩,⟨⟨(R u71 Z749 71),(R Z5824 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,(R Z7409 u80 80),Z1893,Z1893⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1058,(R Z6782 u80 80),Z1058,Z1058⟩,⟨(R u110 Z2175 110),(R Z7740 u28 28),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3564,(R Z5143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5185 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z6810,Z1114,Z1114⟩,(R u12 Z2258 12),Z3635⟩,⟨⟨(R u7 Z317 7),(R (R Z5406 u90 90) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1389,(R Z6942 u80 80),Z1389,Z1389⟩,Z2644,Z3881⟩,⟨⟨Z599,(R (R Z5662 u63 63) u127 127),Z599,Z599⟩,⟨Z1740,Z7141,Z1740,Z1740⟩,(R Z2874 u120 120),Z4624⟩,⟨⟨Z864,Z6155,Z864,Z864⟩,⟨(R u110 Z1961 110),(R Z7474 u80 80),(R u110 Z1961 110),(R u110 Z1961 110)⟩,Z3351,(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5262 u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R Z6845 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u110 Z2328 110),Z3712⟩,⟨⟨(R u7 Z342 7),Z5469,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,Z7041,Z1487,Z1487⟩,(R u56 Z2673 56),(R Z4123 u84 84)⟩,⟨⟨Z653,Z5715,Z653,Z653⟩,⟨Z1831,(R Z7217 u28 28),Z1831,Z1831⟩,(R u57 Z2942 57),(R Z4908 u84 84)⟩,⟨⟨Z938,Z6725,Z938,Z938⟩,⟨Z2041,(R Z7526 u28 28),Z2041,Z2041⟩,Z3433,(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5309 u63 63) u127 127),Z141,Z141⟩,⟨Z1210,Z6885,Z1210,Z1210⟩,(R (R Z2426 u43 43) u63 63),Z3776⟩,⟨⟨(R u65 Z427 65),Z5540,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1600,(R (R Z7072 u28 28) u80 80),Z1600,Z1600⟩,(R (R Z2716 u84 84) u114 114),(R Z4260 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5768 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 Z1853 99),(R Z7302 u80 80),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4942 u90 90)⟩,⟨⟨Z986,Z6750,Z986,Z986⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7623,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3503,(R Z5125 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5362 u63 63) u90 90) u127 127),Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),Z6911,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u121 Z2548 121),Z3840⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5606,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z7096,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2777 62),Z4391⟩,⟨⟨(R u12 Z771 12),(R (R Z5834 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1900,(R Z7415 u80 80),Z1900,Z1900⟩,(R (R Z3118 u122 122) u128 128),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z1072,(R Z6787 u80 80),Z1072,Z1072⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z7746 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3570,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6816,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u12 Z2262 12),Z3661⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,Z6969,Z1393,Z1393⟩,(R u99 Z2651 99),(R Z4060 u90 90)⟩,⟨⟨Z621,(R (R Z5686 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1762 u114 114),Z7163,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u56 Z2885 56),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z882,(R Z6555 u28 28),Z882,Z882⟩,⟨(R u7 Z1987 7),(R Z7485 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3373,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5271 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z6858,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u126 (R u110 Z2380 110) 126),Z3735⟩,⟨⟨(R u71 Z366 71),Z5490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7051,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u56 Z2679 56),(R Z4148 u84 84)⟩,⟨⟨(R Z673 u30 30),Z5736,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1835,(R Z7253 u28 28),Z1835,Z1835⟩,(R u57 Z2946 57),(R Z4914 u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6732,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2052,Z7557,Z2052,Z2052⟩,Z3446,(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5320 u90 90),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6889,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2454,Z3783⟩,⟨⟨Z436,Z5562,Z436,Z436⟩,⟨Z1606,(R Z7078 u80 80),Z1606,Z1606⟩,Z2740,(R Z4276 u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5777 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1859,(R Z7398 u80 80),Z1859,Z1859⟩,(R u121 Z3046 121),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z996 u28 28),Z6760,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2136,(R Z7650 u28 28),Z2136,Z2136⟩,Z3515,(R (R Z5132 u84 84) u114 114)⟩⟩,⟨⟨⟨Z270,(R Z5371 u90 90),Z270,Z270⟩,⟨Z1341,Z6920,Z1341,Z1341⟩,Z2576,Z3861⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5632 u114 114),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7102,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u62 (R u56 Z2786 56) 62),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1922,(R Z7420 u80 80),Z1922,Z1922⟩,(R u62 (R u57 Z3129 57) 62),Z5010⟩,⟨⟨Z1079,(R Z6792 u80 80),Z1079,Z1079⟩,⟨(R u107 (R u99 Z2226 99) 107),Z7808,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3595,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5206 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z6831,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2274 107),Z3675⟩,⟨⟨(R u71 Z330 71),Z5457,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6993 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u99 Z2659 99),Z4075⟩,⟨⟨Z635,(R (R (R Z5697 u63 63) u114 114) u127 127),Z635,Z635⟩,⟨(R u107 (R u99 Z1799 99) 107),Z7168,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,(R (R u56 Z2899 56) u64 64),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6715,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7497,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3384,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5294,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),Z6872,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 (R u110 Z2388 110) 126),Z3754⟩,⟨⟨Z387,(R Z5497 u114 114),Z387,Z387⟩,⟨Z1554,Z7056,Z1554,Z1554⟩,(R u56 Z2683 56),(R Z4160 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5741 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1839 u35 35),Z7267,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u121 Z2957 121),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z971,Z6736,Z971,Z971⟩,⟨Z2078,Z7584,Z2078,Z2078⟩,Z3454,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5338 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z6893,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2472,Z3823⟩,⟨⟨(R u12 Z456 12),(R Z5575 u114 114),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7083,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,Z2758,Z4331⟩,⟨⟨(R u71 Z742 71),(R (R Z5785 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1864,(R Z7403 u80 80),Z1864,Z1864⟩,(R u121 Z3059 121),Z4981⟩,⟨⟨Z1049,(R Z6769 u28 28),Z1049,Z1049⟩,⟨(R Z2159 u46 46),Z7707,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3524,(R Z5138 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5377 u90 90),Z292,Z292⟩,⟨Z1369,Z6928,Z1369,Z1369⟩,Z2585,Z3866⟩,⟨⟨(R u12 Z551 12),(R Z5641 u114 114),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1712,Z7120,Z1712,Z1712⟩,(R u62 Z2792 62),Z4515⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R (R Z7448 u28 28) u80 80),Z1928,Z1928⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1092,(R Z6796 u28 28),Z1092,Z1092⟩,⟨(R u107 (R u99 Z2235 99) 107),Z7813,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3615,(R Z5168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5178 u84 84) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z6805,Z1103,Z1103⟩,(R u12 Z2255 12),Z3620⟩,⟨⟨(R u7 Z309 7),(R Z5399 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1379,(R Z6938 u80 80),Z1379,Z1379⟩,Z2640,Z3877⟩,⟨⟨(R u12 Z561 12),Z5656,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1729,(R Z7132 u28 28),Z1729,Z1729⟩,Z2864,(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z5871 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u46 46),(R Z7463 u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3326,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5241 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),(R Z6842 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3707⟩,⟨⟨(R u7 Z335 7),(R (R Z5463 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1472 u30 30),Z7037,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2670,Z4095⟩,⟨⟨Z650,Z5710,Z650,Z650⟩,⟨Z1818,(R Z7200 u80 80),Z1818,Z1818⟩,(R u57 Z2939 57),(R Z4904 u84 84)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6720,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7518,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3424,(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 Z1197 56),Z6881,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u110 Z2396 110),Z3762⟩,⟨⟨(R u65 Z421 65),Z5521,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1585,(R Z7069 u80 80),Z1585,Z1585⟩,(R (R Z2713 u114 114) u120 120),(R Z4191 u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5749 u63 63) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u99 Z1850 99),(R Z7294 u80 80),(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4939 u90 90)⟩,⟨⟨Z980,Z6744,Z980,Z980⟩,⟨(R u57 Z2089 57),(R Z7596 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3498,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5353 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),Z6899,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z2512 57),Z3830⟩,⟨⟨(R Z488 u76 76),Z5596,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7090,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R Z2769 u118 118) u125 125),Z4344⟩,⟨⟨(R u71 Z751 71),(R Z5826 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z7410 u80 80),Z1894,Z1894⟩,(R (R Z3094 u28 28) u64 64),Z4992⟩,⟨⟨Z1064,(R (R Z6783 u28 28) u80 80),Z1064,Z1064⟩,⟨Z2177,(R Z7742 u28 28),Z2177,Z2177⟩,Z3566,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6813,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2259,Z3641⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1390,Z6955,Z1390,Z1390⟩,(R u99 Z2645 99),(R Z4052 u84 84)⟩,⟨⟨Z603,Z5670,Z603,Z603⟩,⟨Z1753,Z7148,Z1753,Z1753⟩,(R (R Z2875 u120 120) u127 127),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z875,Z6163,Z875,Z875⟩,⟨Z1977,(R Z7479 u80 80),Z1977,Z1977⟩,Z3352,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5264,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),(R Z6846 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2336,Z3713⟩,⟨⟨(R u7 Z343 7),(R (R Z5472 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,(R Z7043 u28 28),Z1490,Z1490⟩,Z2675,(R Z4124 u84 84)⟩,⟨⟨Z654,(R (R Z5716 u63 63) u127 127),Z654,Z654⟩,⟨Z1832,Z7244,Z1832,Z1832⟩,(R u57 Z2943 57),(R Z4910 u84 84)⟩,⟨⟨Z940,Z6726,Z940,Z940⟩,⟨(R u56 Z2042 56),(R Z7528 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3437,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5312 u63 63) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1222,(R Z6886 u80 80),Z1222,Z1222⟩,(R (R Z2427 u43 43) u63 63),Z3778⟩,⟨⟨(R u65 Z428 65),(R (R Z5541 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u127 127),(R Z7073 u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4267 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5773 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 Z1854 99),(R Z7303 u80 80),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u57 Z3020 57),(R Z4945 u90 90)⟩,⟨⟨Z989,Z6751,Z989,Z989⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7625,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3505,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5363 u90 90),Z267,Z267⟩,⟨(R (R Z1311 u28 28) u30 30),Z6912,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u121 Z2550 121),Z3854⟩,⟨⟨(R Z519 u43 43),(R (R Z5607 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z7097 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u62 Z2780 62),Z4392⟩,⟨⟨Z774,(R (R Z5837 u63 63) u127 127),Z774,Z774⟩,⟨Z1903,(R Z7417 u80 80),Z1903,Z1903⟩,(R (R Z3119 u122 122) u128 128),Z5005⟩,⟨⟨Z1075,(R Z6788 u80 80),Z1075,Z1075⟩,⟨(R u107 Z2219 107),(R Z7754 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3572,(R (R Z5151 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5194 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6818,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u107 Z2270 107),Z3663⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,Z6978,Z1427,Z1427⟩,(R u99 Z2655 99),Z4064⟩,⟨⟨Z625,Z5691,Z625,Z625⟩,⟨(R Z1764 u114 114),Z7164,(R Z1764 u114 114),(R Z1764 u114 114)⟩,(R u56 Z2888 56),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z884,Z6611,Z884,Z884⟩,⟨(R u7 Z1992 7),Z7490,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3378,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5276 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z6859,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u126 (R u110 Z2382 110) 126),Z3737⟩,⟨⟨(R u71 Z367 71),(R (R Z5493 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7053 u80 80),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2680,(R Z4149 u84 84)⟩,⟨⟨(R Z674 u46 46),(R (R Z5737 u63 63) u127 127),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1836,(R Z7255 u28 28),Z1836,Z1836⟩,(R u57 Z2947 57),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6733 u80 80),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2057,Z7559,Z2057,Z2057⟩,Z3449,(R Z5094 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5321 u90 90) u114 114),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6890,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2459,Z3784⟩,⟨⟨Z440,Z5564,Z440,Z440⟩,⟨Z1614,(R Z7079 u80 80),Z1614,Z1614⟩,Z2741,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1860,(R Z7400 u80 80),Z1860,Z1860⟩,(R u121 (R u107 Z3047 107) 121),Z4955⟩,⟨⟨Z1023,Z6762,Z1023,Z1023⟩,⟨Z2145,(R Z7688 u28 28),Z2145,Z2145⟩,Z3519,(R Z5133 u84 84)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5372 u63 63) u90 90) u127 127),Z287,Z287⟩,⟨Z1358,(R Z6922 u28 28),Z1358,Z1358⟩,Z2579,Z3862⟩,⟨⟨(R u12 Z547 12),Z5634,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7103,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u62 (R u56 Z2787 56) 62),Z4483⟩,⟨⟨(R u1 Z817 1),(R (R Z5849 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,(R Z7421 u80 80),Z1923,Z1923⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1082,Z6793,Z1082,Z1082⟩,⟨(R u107 (R u99 Z2230 99) 107),Z7809,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3609,(R (R (R Z5156 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z6834,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2276 107),Z3677⟩,⟨⟨(R u71 Z331 71),(R Z5458 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6995 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2661,Z4079⟩,⟨⟨Z644,Z5700,Z644,Z644⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z7188 u80 80),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,(R (R u56 Z2900 56) u64 64),(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6716 u80 80),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2013 71),Z7498,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3385,(R (R Z5067 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),Z6874,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 (R u110 Z2390 110) 126),Z3756⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1579 u63 63),(R Z7058 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u56 Z2684 56),(R Z4164 u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5742 u63 63) u114 114) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1844,Z7270,Z1844,Z1844⟩,(R u121 Z2961 121),(R Z4921 u90 90)⟩,⟨⟨Z973,Z6737,Z973,Z973⟩,⟨(R Z2079 u120 120),Z7586,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3456,(R Z5098 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6895,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2480 u46 46) u64 64),Z3824⟩,⟨⟨Z459,(R (R (R Z5576 u63 63) u114 114) u127 127),Z459,Z459⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7084,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2761,Z4332⟩,⟨⟨(R u71 Z745 71),(R (R Z5788 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1870,(R Z7405 u80 80),Z1870,Z1870⟩,(R u121 (R u107 Z3060 107) 121),(R Z4985 u114 114)⟩,⟨⟨Z1053,Z6777,Z1053,Z1053⟩,⟨(R Z2161 u46 46),Z7708,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3531,(R Z5140 u84 84)⟩⟩,⟨⟨⟨Z293,(R Z5380 u90 90),Z293,Z293⟩,⟨Z1370,(R Z6932 u80 80),Z1370,Z1370⟩,Z2586,Z3868⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1718,Z7123,Z1718,Z1718⟩,Z2825,Z4523⟩,⟨⟨(R u65 Z845 65),(R Z5858 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R (R Z7449 u28 28) u80 80),Z1931,Z1931⟩,Z3317,Z5034⟩,⟨⟨Z1095,Z6801,Z1095,Z1095⟩,⟨(R u107 Z2238 107),Z7835,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3616,(R Z5170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18585 ok18585)
