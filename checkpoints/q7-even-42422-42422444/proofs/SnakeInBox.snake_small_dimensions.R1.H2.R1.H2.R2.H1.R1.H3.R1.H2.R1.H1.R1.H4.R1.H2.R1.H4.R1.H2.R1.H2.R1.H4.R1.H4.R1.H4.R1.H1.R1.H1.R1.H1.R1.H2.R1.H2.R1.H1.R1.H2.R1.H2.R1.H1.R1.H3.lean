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
private def s38113 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182333959) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 918834384642424884) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921869) (lf 1130525561388253192) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 7674737322161552801800) (lf 1007735) (lf 1007735))) (node (node (lf 112711552835717) (lf 85769020932124) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 102266795671606) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 1130517866014703642) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058959399813308) (lf 6125012668180596998164) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 5972860937) (lf 900814488306286632) (lf 5972860937) (lf 5972860937)) (node (lf 1432179320012849182) (lf 8486511182484352008250) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332690018385) (lf 1130534360165761072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 936831191771381782) (lf 3244331) (lf 3244331))) (node (node (lf 53328528793629) (lf 123152416636968) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630151028807) (lf 9150539935839179931724) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 7453151213295266594824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 936849888703545382) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106663500726404) (lf 12482723851) (lf 106663500726404) (lf 106663500726404)) (node (lf 11068532859376786243596) (lf 1116994970222805044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323589) (lf 1130517865075179532) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 7527109337371195686940) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 8265096208204882935862) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254024700054) (lf 1071944680097038368) (lf 135254024700054) (lf 135254024700054)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603027) (lf 136347495333928) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744801) (lf 7822338327135587500096) (lf 141300197744801) (lf 141300197744801)) (node (lf 1013431976714698912) (lf 1130525565012131902) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522869) (lf 6125057710773940551712) (lf 3522869) (lf 3522869))) (node (node (lf 2617548835) (lf 6863008545114027376684) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 981901274113589332) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047028777) (lf 8781325793804024987656) (lf 7047028777) (lf 7047028777)) (node (lf 3539297) (lf 1044936280029069354) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 868363) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1117002666804314164) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1130512368053829652) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 7305604284502109274124) (lf 2023655) (lf 2023655))) (node (node (lf 14161207443) (lf 8043681221830785957916) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 7379562422871689527354) (lf 136352328261814) (lf 136352328261814)) (node (lf 50033349713947) (lf 1130511269750145062) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 855765298966937620) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 1035930175722176552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5570617411) (lf 9150620994035402981440) (lf 5570617411) (lf 5570617411)) (node (lf 15906660549) (lf 1130517869235929162) (lf 15906660549) (lf 15906660549)) (node (lf 3440961) (lf 909815091565248544) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 126458467762266) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288167125515646877738) (lf 738665111585325064) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441009) (lf 104465953390654) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13422895236) (lf 774704901304713244) (lf 13422895236) (lf 13422895236)) (node (lf 3288703017) (lf 1117012562409111604) (lf 3288703017) (lf 3288703017)) (node (lf 14698586323) (lf 1130514567211335702) (lf 14698586323) (lf 14698586323)) (node (lf 1007707) (lf 1044936278015803404) (lf 1007707) (lf 1007707))) (node (node (lf 116558232961156) (lf 116558702215196) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 8265060181606887161914) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 1130525563669954602) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 6272631657866327261206) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 981896874993221672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 117111478853827) (lf 116561655005256) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808365607) (lf 5460866824533992112136) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457353) (lf 8781442902787499622436) (lf 3457353) (lf 3457353))) (node (node (lf 126456052375714) (lf 8265096202707324796972) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958118) (lf 7010555456314998652936) (lf 1958118) (lf 1958118)) (node (lf 3219847) (lf 130854232637528) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 837764092583575559) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 1035927976698888244) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1130485979237498892) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007715) (lf 8560226073697495678984) (lf 1007715) (lf 1007715))) (node (node (lf 112161729912964) (lf 7084369465202851627036) (lf 112161729912964) (lf 112161729912964)) (node (lf 1387172460461703204) (lf 7527172402059630149686) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 117112082825364) (lf 1130534358689366042) (lf 117112082825364) (lf 117112082825364)) (node (lf 141303889002688) (lf 6125039689778361270292) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1269787) (lf 94565113888808) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 1035930175990972474) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457315920) (lf 138002266783818) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440941) (lf 6125039693076896153626) (lf 3440941) (lf 3440941))) (node (node (lf 53328528777233) (lf 15435874344) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736546106405347334) (lf 9150566957436944203852) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076843046387410583718) (lf 8781316786604770230280) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 1071957877524906022) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 12885426187) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 954868679756480564) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 1130534357749841932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 837755299711893532) (lf 3288604689) (lf 3288604689)) (node (lf 135802505339063) (lf 116560447045686) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 792723702625468452) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 8781397857995132813332) (lf 3293449) (lf 3293449))) (node (node (lf 119857237680274) (lf 918834384642424872) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115288670369) (lf 8043735284817523802176) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430625952) (lf 1130514570298343492) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3359035) (lf 7010510433512864399392) (lf 3359035) (lf 3359035))) (node (node (lf 6644097059) (lf 819749697295401004) (lf 6644097059) (lf 6644097059)) (node (lf 57729259986953) (lf 9150593983432754987092) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 6051252706886319079432) (lf 15638257865) (lf 15638257865)) (node (lf 3457383) (lf 882806693846089776) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7231862348606289805445) (lf 85765396955164) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564849) (lf 1035940071326974004) (lf 1564849) (lf 1564849)) (node (lf 5436448841) (lf 137998642118676) (lf 5436448841) (lf 5436448841)) (node (lf 13872496543863466164312) (lf 6051252709085342334988) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 9150485866255372320796) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 8265006138411358617658) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388194831515674) (lf 137999850078246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424537) (lf 7674755343157132083220) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638235) (lf 954868679756480552) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 136352327729216) (lf 15235326147) (lf 15235326147)) (node (lf 15637979301) (lf 1130534361910591562) (lf 15637979301) (lf 15637979301)) (node (lf 3547567) (lf 8781695102167609573408) (lf 3547567) (lf 3547567))) (node (node (lf 11611185315) (lf 7822320301741961707564) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 126458870415456) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742765) (lf 828753600028393480) (lf 7315742765) (lf 7315742765)) (node (lf 3539313) (lf 936856486981271620) (lf 3539313) (lf 3539313)))) (node (node (node (lf 221195) (lf 7527046286976412385308) (lf 221195) (lf 221195)) (node (lf 11215908654132547092496) (lf 15033172020) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728707) (lf 1130531059885998102) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 8781695091172493295628) (lf 1007725) (lf 1007725))) (node (node (lf 3691241495) (lf 119857237147676) (lf 3691241495) (lf 3691241495)) (node (lf 12953559227) (lf 112162668904506) (lf 12953559227) (lf 12953559227)) (node (lf 14832803997) (lf 101166881923120) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 747680007421476886) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615890572) (lf 13690830888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14295802051) (lf 119860189937736) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643271) (lf 6272523563778688778248) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293515) (lf 1044925280483475492) (lf 3293515) (lf 3293515))) (node (node (lf 26940786663433) (lf 8265123224305089069100) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1130491476527284232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449747505) (lf 855785093397463048) (lf 7449747505) (lf 7449747505)) (node (lf 3441021) (lf 891820484265033796) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548899) (lf 425995) (lf 548899) (lf 548899)) (node (lf 102266125508770) (lf 864793387331960884) (lf 102266125508770) (lf 102266125508770)) (node (lf 12249124496039062568972) (lf 1130494775330652172) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 8043600157037493141532) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 900819988146356278) (lf 1499191) (lf 1499191)) (node (lf 14967005335) (lf 1130500274231050272) (lf 14967005335) (lf 14967005335)) (node (lf 3219847) (lf 7674566191972782178324) (lf 3219847) (lf 3219847))) (node (node (lf 50029725442067) (lf 102258474123304) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028272) (lf 7527172407557188288576) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401054597152) (lf 138003608961118) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 7674611231267590848538) (lf 3211569) (lf 3211569))) (node (node (lf 53330676293649) (lf 819749693805723692) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503777987) (lf 9150593979034708475980) (lf 15503777987) (lf 15503777987)) (node (lf 8121032807) (lf 6124994647185017716744) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 882796792335859750) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 116555346771979) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 1116998268757737524) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1130491477332590612) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 8781316788803793485836) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 7822284264148849655836) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 8486511180285328752694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901717) (lf 1130512369127571492) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 828759098391920660) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1035927976698888232) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595545760) (lf 116561118134336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892579) (lf 1130525565414785092) (lf 1892579) (lf 1892579)) (node (lf 3506491) (lf 8560081971703559094304) (lf 3506491) (lf 3506491))) (node (node (lf 11476967587) (lf 7379535393577343860780) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 1117009263874359380) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030211084331) (lf 7010483398720960593928) (lf 61030211084331) (lf 61030211084331)) (node (lf 3441003) (lf 999900284157935664) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 900805692213231644) (lf 581639) (lf 581639)) (node (lf 1958059) (lf 1008922871206674484) (lf 1958059) (lf 1958059)) (node (lf 123709085556937) (lf 1130491477466808342) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956300009) (lf 738667310608580620) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5704491029) (lf 918820093004709916) (lf 5704491029) (lf 5704491029)) (node (lf 34638576050203) (lf 105565599039546) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1130500274902138922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 1044916484390453268) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 1116998268757737512) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 918844282260521032) (lf 14161633475) (lf 14161633475)) (node (lf 127558517031076) (lf 1044949470611832912) (lf 127558517031076) (lf 127558517031076)) (node (lf 3162439) (lf 747687704002871332) (lf 3162439) (lf 3162439))) (node (node (lf 56628540153895) (lf 9150485875051465343020) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595131529) (lf 15435907174) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941709) (lf 7674593206973476683784) (lf 1941709) (lf 1941709)) (node (lf 3375481) (lf 108863999901766) (lf 3375481) (lf 3375481)))) (node (node (node (lf 24740152582149) (lf 819740897712701468) (lf 24740152582149) (lf 24740152582149)) (node (lf 3691421747) (lf 16643981364) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130494776270176282) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 6493929535256949604372) (lf 2056413) (lf 2056413))) (node (node (lf 2214780949) (lf 123155772080156) (lf 2214780949) (lf 2214780949)) (node (lf 12953559197) (lf 954865382698156090) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034719) (lf 1130512369932877872) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227943) (lf 792716003695263766) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 116555346772008) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805324288167) (lf 5903624711100845686792) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128485) (lf 1008900881645305900) (lf 57727649128485) (lf 57727649128485)) (node (lf 119860459299010) (lf 1130500272620437512) (lf 119860459299010) (lf 119860459299010)) (node (lf 7047094321) (lf 101164197281800) (lf 7047094321) (lf 7047094321)) (node (lf 3383707) (lf 936857580050448454) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 900822184887795723) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 981886979388424244) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 1130512367516958732) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 9961593097067841011718) (lf 9150404801462079504412) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 11437512784544503578662) (lf 8265060179407863906358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716375) (lf 1130514567882424352) (lf 16577716375) (lf 16577716375)) (node (lf 3350935) (lf 6125057704176870785044) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 116553870114856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 8486403099391829803072) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490593) (lf 1130512370872401982) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391797) (lf 1044936278955327514) (lf 3391797) (lf 3391797))) (node (node (lf 15033704604) (lf 1008900880973856812) (lf 15033704604) (lf 15033704604)) (node (lf 48933166964805) (lf 1117004865827848268) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500754985) (lf 7010438362724686807048) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 1071947978161979430) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 123152416636939) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 981894675969933364) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1130500273425743892) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 6051225687487578062860) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 9150449837458353291292) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 126456051843126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1130496976098770982) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 936849887495585812) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 864793387331960872) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 119859653066816) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 138001997561926) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 855771896036704288) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 9150422824656682041388) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 1008926170412744794) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 6125057697579801018376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 936845485422542896) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047612444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176731369638) (lf 14227767348) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15034097864) (lf 1130500273559961622) (lf 15034097864) (lf 15034097864)) (node (lf 140754200477880) (lf 882806691430170636) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 117108525670547) (lf 8265096193911231774748) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276699) (lf 8486403096093294919738) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 1130512369530224682) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 6493974572352735019030) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 1035937872303685672) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 8265096218100487585864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616163) (lf 130850138996824) (lf 61029942616163) (lf 61029942616163)) (node (lf 3293511) (lf 828759099465662500) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912192639614982) (lf 8265060173910305767468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044945627757707400) (lf 137998776573974) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960551) (lf 6494019600652427411464) (lf 7449960551) (lf 7449960551)) (node (lf 3473785) (lf 1044946176573243466) (lf 3473785) (lf 3473785)))) (node (node (node (lf 81000834017446539126980612) (lf 918820090991247388) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 8043618185729653817398) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1130507970409906202) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105533) (lf 675621313871790100) (lf 2105533) (lf 2105533))) (node (node (lf 5972959255) (lf 136349911810076) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244535) (lf 8486484160886587736122) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312102422429726) (lf 96765278355504) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3424553) (lf 1044936278686892054) (lf 3424553) (lf 3424553))) (node (node (lf 4228112407) (lf 119853881704488) (lf 4228112407) (lf 4228112407)) (node (lf 13758931077) (lf 13422641224) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 6493920521460625080328) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 855785095410728998) (lf 3244369) (lf 3244369))) (node (node (lf 10920940888539839889416) (lf 1116987273641803820) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119860459299010) (lf 1130512367248523272) (lf 119860459299010) (lf 119860459299010)) (node (lf 1657385142991847472) (lf 8560145008904202862600) (lf 1657385142991847472) (lf 1657385142991847472)) (node (lf 10469212171) (lf 1044949469739286608) (lf 10469212171) (lf 10469212171)))))) (node (node (node (node (node (lf 155653) (lf 100059182333963) (lf 155653) (lf 155653)) (node (lf 10994520700901422022666) (lf 954863182198259764) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551710789) (lf 1130531058946473992) (lf 59928551710789) (lf 59928551710789)) (node (lf 974947) (lf 891787498916200456) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 1116978477548339228) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 7379562420672666271798) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 137999044771866) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018081) (lf 693635712381304852) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972959241) (lf 918828887084204072) (lf 5972959241) (lf 5972959241)) (node (lf 106115691405495) (lf 1008908578226700346) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690018337) (lf 104465953677374) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 1044917583902081046) (lf 3260715) (lf 3260715))) (node (node (lf 53330676293663) (lf 1117015860944044072) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027628456416746422278) (lf 116561923440716) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394310) (lf 7674512142180183867400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539285) (lf 101166210547750) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 954868679756480523) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 12482723892) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 137998105247756) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 7822257242551085383708) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 8486457137089800208438) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830006422) (lf 1130534359092019232) (lf 135254830006422) (lf 135254830006422)) (node (lf 3178761) (lf 828753600833699860) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 426024) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 8265060184905422045248) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214564941984) (lf 1130531062570352702) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 6493992592248802672672) (lf 3359031) (lf 3359031))) (node (node (lf 2885984291) (lf 7379517379178834346028) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 119860995244116) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 5903651732698609958920) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359079) (lf 1071957877793341482) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 16643981319) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 13422362676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1130514567077117972) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 8265042150715703230492) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 7527136375461634375738) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844703002698) (lf 1130512369261789222) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 7453367392674450538516) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 102261695397928) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13356277955) (lf 126456722931776) (lf 13356277955) (lf 13356277955)) (node (lf 15235326117) (lf 138002265997386) (lf 15235326117) (lf 15235326117)) (node (lf 3473729) (lf 936836689329520672) (lf 3473729) (lf 3473729))) (node (node (lf 29140078370853) (lf 9150449846254446313516) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 1117012562409242714) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 1044939579503476798) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1638537) (lf 6715389547731715719196) (lf 1638537) (lf 1638537)) (node (lf 4362477613) (lf 14630469684) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 1130517865746268182) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 1071957875780075532) (lf 1007675) (lf 1007675))) (node (node (lf 954848892909928580) (lf 8265123215508996046876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 8486421110491804434490) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 1130531061228175402) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 6493992586751244533782) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939732) (lf 1008918473160097832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490495683) (lf 8265123239698251857992) (lf 13490495683) (lf 13490495683)) (node (lf 65428391780391) (lf 5682227753418909384712) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162443) (lf 101166076330020) (lf 3162443) (lf 3162443))) (node (node (lf 26940786663461) (lf 954857686116761644) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979639883) (lf 1130484879457419272) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976881) (lf 792708307113869320) (lf 7449976881) (lf 7449976881)) (node (lf 3375485) (lf 1044957171689521246) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286731) (lf 954857684640038923) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 100062672109620) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162573) (lf 1130488178260787212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007699) (lf 1044909887320686600) (lf 1007699) (lf 1007699))) (node (node (lf 112161730035853) (lf 7379517370382741323804) (lf 112161730035853) (lf 112161730035853)) (node (lf 1387172460461703188) (lf 7822320307239519846454) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990909030104334484) (lf 1130493677161185312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 6493974571253223391252) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 1116987273641295912) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935583414) (lf 126456320278586) (lf 105565935583414) (lf 105565935583414)) (node (lf 1585320401457315872) (lf 114361558278224) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 7453205266386399789082) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293661) (lf 136347495776296) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 119860458373196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 5682272789415183171592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473755) (lf 8560145025396877279270) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409392645) (lf 13422362635) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511141) (lf 981890277923356724) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1130485979774369812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126035161941164210) (lf 666609716570521612) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436088337) (lf 9150422815860589019164) (lf 5436088337) (lf 5436088337)) (node (lf 101717107859607) (lf 8265123229802647207990) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1130500274499485732) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 6494019607249497178132) (lf 3178765) (lf 3178765))) (node (node (lf 119859250954395) (lf 954863182198259752) (lf 119859250954395) (lf 119859250954395)) (node (lf 141300197695665) (lf 8265096213702441074752) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 936856482887630916) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8560036935707285307424) (lf 3391803) (lf 3391803))) (node (node (lf 3422904355) (lf 9150404810258172526636) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852101) (lf 123159530176596) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 6125039683181291503624) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178857) (lf 891813893100847152) (lf 3178857) (lf 3178857)))) (node (node (node (lf 73735) (lf 819740897712603164) (lf 73735) (lf 73735)) (node (lf 1958065) (lf 112157300195380) (lf 1958065) (lf 1958065)) (node (lf 6510223437) (lf 1130525562193559572) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583272) (lf 6125039685380314759180) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 8486367067296275890234) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 1130525563401519142) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 909808494495481876) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682651) (lf 981890277923356712) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624729795) (lf 7822338331533634011208) (lf 13624729795) (lf 13624729795)) (node (lf 15906414757) (lf 114357464399952) (lf 15906414757) (lf 15906414757)) (node (lf 3178821) (lf 6494001601647080685604) (lf 3178821) (lf 3178821))) (node (node (lf 11611185285) (lf 8265042159511796252716) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147913) (lf 1117015860944126048) (lf 128106595147913) (lf 128106595147913)) (node (lf 893005) (lf 7010510420318724866056) (lf 893005) (lf 893005)) (node (lf 3359091) (lf 107764488273988) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 7822194192156302082076) (lf 352267) (lf 352267)) (node (lf 12953460909) (lf 15435874356) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 1130534358420930582) (lf 1728659) (lf 1728659)) (node (lf 208915397509228) (lf 5903633724897170210836) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10256632915856606773254) (lf 8486511165991677591580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 138001058758704) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 8781397859094644441110) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 981901273039798312) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 8486511190180933402696) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608643239) (lf 6493884492663606050824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375437) (lf 1071946878650351652) (lf 3375437) (lf 3375437))) (node (node (lf 57727649128487) (lf 8486484153190006341676) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385855918090) (lf 1130493675550572552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315726417) (lf 882806691161735176) (lf 7315726417) (lf 7315726417)) (node (lf 3473789) (lf 936856480538820676) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 900822184887795764) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531337228) (lf 1130496974353940492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 8264961085922410414108) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 9150485880549023481910) (lf 34638307680295) (lf 34638307680295)) (node (lf 14161600663) (lf 138001058627616) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 720657310145576980) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 105557411659816) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 7822320312737077985344) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212113) (lf 138004280049768) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 7674638252865355120666) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919820304) (lf 900814488306352172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457260597442) (lf 123158993305676) (lf 126457260597442) (lf 126457260597442)) (node (lf 7047274569) (lf 6272568599774962565128) (lf 7047274569) (lf 7047274569)) (node (lf 3293535) (lf 891803991590617126) (lf 3293535) (lf 3293535)))) (node (node (node (lf 4630814725) (lf 14227767307) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 12885426228) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1130493676355878932) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 6051207673089068548108) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 8043645193033766928412) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1008906379203444790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1130514568150859812) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 792714904183635988) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 100062672109608) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602264933595480224) (lf 8265123235300205346880) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1859779) (lf 1130534361507938372) (lf 1859779) (lf 1859779)) (node (lf 3522875) (lf 101165807894560) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 7527109346167288709164) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 14227947604) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 7674566185375712411656) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457387) (lf 1044936280431722544) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 918820090991149084) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 1035944469373550644) (lf 1564839) (lf 1564839)) (node (lf 123159329734856) (lf 1130493676490096662) (lf 123159329734856) (lf 123159329734856)) (node (lf 141303956185273) (lf 828753600296828940) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5704687637) (lf 9150503880653881835548) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957909034) (lf 7822320309438543102010) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675162) (lf 138001058709546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 1071938082557329428) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 12885426216) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 129757540286628) (lf 1044949471014486096) (lf 129757540286628) (lf 129757540286628)) (node (lf 3211591) (lf 8560036937906308562980) (lf 3211591) (lf 3211591))) (node (node (lf 10846928731713944436742) (lf 109962706092076) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107132035209) (lf 136354877866086) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941677) (lf 747672310840082440) (lf 1941677) (lf 1941677)) (node (lf 3408249) (lf 1044943977549987910) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 837755296490618908) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 7084387493895012302902) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 1130496975293464602) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056381) (lf 828744804740546580) (lf 2056381) (lf 2056381))) (node (node (lf 1543675913) (lf 1035913683316555804) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 9150539925943575281722) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 1130514568956166192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 855785094336987158) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 1117009263874179112) (lf 2080595991) (lf 2080595991)) (node (lf 13490495621) (lf 1035937872572366920) (lf 13490495621) (lf 13490495621)) (node (lf 128108608413863) (lf 6051198663690790535176) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490125) (lf 7010555472807673069606) (lf 3490125) (lf 3490125))) (node (node (lf 57727112224777) (lf 9150593961442522431532) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860459299010) (lf 138001058430984) (lf 119860459299010) (lf 119860459299010)) (node (lf 1657385143260479568) (lf 1044936277747367944) (lf 1657385143260479568) (lf 1657385143260479568)) (node (lf 864776894657298439) (lf 8560226109981379395658) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 1335443) (lf 954865381221548043) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1008908577555300404) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1130514566540247052) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 918834386655871030) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254830104774) (lf 936836691678330912) (lf 135254830104774) (lf 135254830104774)) (node (lf 3449251) (lf 6272631656766815633428) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897477251082) (lf 119852807651368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744825) (lf 900825485704495168) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890896033) (lf 1130514569895690302) (lf 123709890896033) (lf 123709890896033)) (node (lf 3424565) (lf 909811793030365210) (lf 3424565) (lf 3424565))) (node (node (lf 15033958561) (lf 94565113954348) (lf 15033958561) (lf 15033958561)) (node (lf 57729259987013) (lf 13691076684) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273269289) (lf 7453160220494521352200) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440993) (lf 8781695105466144456742) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 15033171979) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1008916274136809524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 101165002874900) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1116992771199942710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 101165002588180) (lf 3293455) (lf 3293455))) (node (node (lf 10477894764999764770828) (lf 954865381221548072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033730115) (lf 1008911876761583680) (lf 5033730115) (lf 5033730115)) (node (lf 15906709731) (lf 1130525565549002822) (lf 15906709731) (lf 15906709731)) (node (lf 3350935) (lf 8560145022098342395936) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745161) (lf 9150593986731289870426) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 6272631650169745866760) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309935) (lf 1044931877553242160) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122436) (lf 85769020833820) (lf 1122436) (lf 1122436)) (node (lf 1450033) (lf 1008926169741606964) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 138001058545686) (lf 1728595) (lf 1728595)) (node (lf 136905708339384) (lf 891813890684928012) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108525670533) (lf 8486457122796149047324) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 9150485882748046737466) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 828750302432985110) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 109958276907048) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953832472922519257092) (lf 8486457146985404858440) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029942616135) (lf 138004682096728) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7674638258362913259556) (lf 3342663) (lf 3342663))) (node (node (lf 12282290339) (lf 918828889097732140) (lf 12282290339) (lf 12282290339)) (node (lf 1044949476249747592) (lf 138001460928574) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960527) (lf 828755799051681800) (lf 7449960527) (lf 7449960527)) (node (lf 3506553) (lf 114361558040656) (lf 3506553) (lf 3506553)))) (node (node (node (lf 81000834017453136398098442) (lf 954848888547082268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550856883) (lf 8264979114614571089974) (lf 12550856883) (lf 12550856883)) (node (lf 102762974708232082422267924) (lf 1130511268944838682) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1941725) (lf 8559964871516177481748) (lf 1941725) (lf 1941725))) (node (node (lf 5972877321) (lf 94561490010152) (lf 5972877321) (lf 5972877321)) (node (lf 35738356244511) (lf 981886980462428218) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321435) (lf 138000521166896) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 1071957876451164182) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 1117012562409111592) (lf 6375596055) (lf 6375596055)) (node (lf 14295801989) (lf 136352864600136) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941383) (lf 828743704423596040) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391829) (lf 882806693175001126) (lf 3391829) (lf 3391829))) (node (node (lf 10920940892388331929608) (lf 11543593004) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14631395522) (lf 1130514566271811592) (lf 14631395522) (lf 14631395522)) (node (lf 1657384043480219696) (lf 7305793433487435923464) (lf 1657384043480219696) (lf 1657384043480219696)) (node (lf 94560953106443) (lf 1071971067906162768) (lf 94560953106443) (lf 94560953106443)))))) (node (node (node (node (node (lf 286725) (lf 327691) (lf 286725) (lf 286725)) (node (lf 10994736873683535806474) (lf 981884780365135924) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 1130534357481406472) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 909801897425715208) (lf 974931) (lf 974931))) (node (node (lf 94568470126724) (lf 10469408796) (lf 94568470126724) (lf 94568470126724)) (node (lf 837769598262853778) (lf 864791191127326774) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120960574963908) (lf 1130525562596212762) (lf 120960574963908) (lf 120960574963908)) (node (lf 17249018049) (lf 8781343814799604269076) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056276323024916) (lf 981879282806915112) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953575611) (lf 9150593969139103825978) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 138001461477438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 1071939182068957206) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 15033172008) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 8486484170782192386124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 666607517547266056) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 999900283486847014) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 1008911876090232839) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 900825483422728244) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 1130525561656688652) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 8043618171436002656284) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 954863183674900534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 1130494776941264932) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211529) (lf 747678907909849108) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 837769590141796392) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171361) (lf 918839884214009920) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005126304) (lf 1130534361105285182) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408183) (lf 6494001599448057430048) (lf 3408183) (lf 3408183))) (node (node (lf 2886000675) (lf 7527091331768779194412) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 8486511196778003169364) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196222757367775272) (lf 7453178234893030866952) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408231) (lf 8560226092389193351210) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 16643981323) (lf 13221666949) (lf 13221666949)) (node (lf 1450155) (lf 981896874993221684) (lf 1450155) (lf 1450155)) (node (lf 1712209) (lf 1130517865612050452) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 8559982881516640485388) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 8486403079600620503068) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 7822284280641524072506) (lf 16644513974) (lf 16644513974)) (node (lf 12765696389844703002650) (lf 1130514568285077542) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 7674728321559367811092) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 1116994970222805032) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 1116998268758081600) (lf 13624713411) (lf 13624713411)) (node (lf 15906709701) (lf 1130525565817438282) (lf 15906709701) (lf 15906709701)) (node (lf 3506497) (lf 8560226086891635212320) (lf 3506497) (lf 3506497))) (node (node (lf 88253503491431971867082756) (lf 105564659515436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 14630600794) (lf 110514274869385) (lf 110514274869385)) (node (lf 893035) (lf 8781388844198808289288) (lf 893035) (lf 893035)) (node (lf 3482023) (lf 891820490707484740) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13422895236) (lf 6862963500321660567580) (lf 13422895236) (lf 13422895236)) (node (lf 35737416572945) (lf 1035951066443415604) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 137998776336406) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 7674737324360576057356) (lf 2056411) (lf 2056411))) (node (node (lf 116558702747780) (lf 981870487788011548) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224218816401005428890) (lf 918836585679126586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101304989) (lf 1130534359763107882) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 738672808166719510) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 112157300195368) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289283) (lf 981894677043822664) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 5903588682303826657288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 1044936279626416164) (lf 3195211) (lf 3195211))) (node (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449944145) (lf 8560081958509419560968) (lf 7449944145) (lf 7449944145)) (node (lf 3391869) (lf 1071984267011932264) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286739) (lf 11543085067) (lf 286739) (lf 286739)) (node (lf 102815948431523) (lf 1116992771199516724) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 1130491476795719692) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007667) (lf 1071931485487562760) (lf 1007667) (lf 1007667))) (node (node (lf 918828892453707908) (lf 7527091322972686172188) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363716796102272647188) (lf 8043681236124437119030) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120960574849172) (lf 1130494776672829472) (lf 120960574849172) (lf 120960574849172)) (node (lf 3187075) (lf 828750302298767380) (lf 3187075) (lf 3187075))) (node (node (lf 50029859676187) (lf 11543085096) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581121) (lf 12483117114) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 114361558327376) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 720660608680460314) (lf 3522861) (lf 3522861))) (node (node (lf 4362346513) (lf 868392) (lf 4362346513) (lf 4362346513)) (node (lf 13490512067) (lf 8486511192379956658252) (lf 13490512067) (lf 13490512067)) (node (lf 9076870067985174806694) (lf 5903633718300100444168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 7305793449980110340134) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 112157300195339) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1008911876090232884) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1130488178797658132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 8191020978444014092300) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 102265050841116) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 981884781439172662) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 138001058660388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 828755799856988180) (lf 3195149) (lf 3195149))) (node (node (lf 981886983818403986) (lf 981884780365135912) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 141300197695649) (lf 954868681233039424) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 1130517868833275972) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 8781397864592202580000) (lf 3440955) (lf 3440955))) (node (node (lf 6644129827) (lf 100067101294636) (lf 6644129827) (lf 6644129827)) (node (lf 57729796874309) (lf 1035944469642133588) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 6493974564656153624584) (lf 16712016073) (lf 16712016073)) (node (lf 3359083) (lf 936849889374634032) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 837755296490520604) (lf 188423) (lf 188423)) (node (lf 1400999) (lf 1117004865827602484) (lf 1400999) (lf 1400999)) (node (lf 6510223433) (lf 1130534358286712852) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583256) (lf 720652912099065868) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46731190509587) (lf 8265060165114212745244) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576115755) (lf 864793390150582330) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 1130531060959739942) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 8781559987581718446100) (lf 3522841) (lf 3522841))) (node (node (lf 86322065875085) (lf 1008911876090232872) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 8265060189303468556360) (lf 14161600707) (lf 14161600707)) (node (lf 129757943185604) (lf 138002668650576) (lf 129757943185604) (lf 129757943185604)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205))) (node (node (lf 94569074278532) (lf 8486403088396713525292) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 15033253984) (lf 128107132035269) (lf 128107132035269)) (node (lf 892973) (lf 7231871349203642138632) (lf 892973) (lf 892973)) (node (lf 3391859) (lf 1044942878038360132) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 774704904928591900) (lf 614411) (lf 614411)) (node (lf 12886352044) (lf 136347495776308) (lf 12886352044) (lf 12886352044)) (node (lf 14698569923) (lf 1130491477735243802) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 6124994653782087483412) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 1008892085552283676) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 8265096210403906191418) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 1130507971886301232) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 6494019608349008805910) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 1008922871206674472) (lf 2214846487) (lf 2214846487)) (node (lf 13758963909) (lf 1008916274808094792) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 5534689829625983565832) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391821) (lf 8781695104366632828964) (lf 3391821) (lf 3391821))) (node (node (lf 57727112241161) (lf 981879283881033772) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 1130494775062216712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726385) (lf 891813890416492552) (lf 7315726385) (lf 7315726385)) (node (lf 3506557) (lf 1044942872669519940) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 12214255627) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 918836583665713204) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1130500272888872972) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395718072385586) (lf 5903624713299868942348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647179) (lf 8486322014807327686684) (lf 647179) (lf 647179)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 1130507970812559392) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 8560009907512451268628) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 109955995041832) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926222913568) (lf 8043681241621995257920) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212065) (lf 138004682702958) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 936849887898239002) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454621) (lf 918828887084269612) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 1035940071595622476) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 6493929528659879837704) (lf 7047274537) (lf 7047274537)) (node (lf 3318163) (lf 936839987864404006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 14630469639) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 918844280247222324) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1130494775867523092) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9150593966940080570422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 1130517866685792292) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 8560081965106489327636) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1116992771199516712) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602263833815416992) (lf 981890278997311552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859747) (lf 1130514570432561222) (lf 1859747) (lf 1859747)) (node (lf 3244351) (lf 1044936279357980704) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 8043618180232095678508) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 136353669906516) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076801099) (lf 720650713075810312) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506539) (lf 1071957878195994672) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2751602697) (lf 954848888546983964) (lf 2751602697) (lf 2751602697)) (node (lf 1958055) (lf 116555346772020) (lf 1958055) (lf 1958055)) (node (lf 14027423944) (lf 1130494776001740822) (lf 14027423944) (lf 14027423944)) (node (lf 140754200477928) (lf 765688908372852748) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 46731190509573) (lf 112160655638556) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957909018) (lf 8043681238323460374586) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029609626) (lf 1130507971483648042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293467) (lf 8781695095570539806740) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 918844280247222312) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 112163608428616) (lf 1613893) (lf 1613893)) (node (lf 129757942939812) (lf 1130534362313244752) (lf 129757942939812) (lf 129757942939812)) (node (lf 3227975) (lf 8781397866791225835556) (lf 3227975) (lf 3227975))) (node (node (lf 10847144904496058220550) (lf 7822338316140471222316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044949476249747652) (lf 16643981418) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906480301) (lf 8560036922513145774088) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 1071965575314260038) (lf 3424633) (lf 3424633)))) (node (node (node (lf 80999653353768227677749252) (lf 864776894657495068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 7379535399074901999670) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 1130500273828397082) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 7010438369321756573716) (lf 2105581) (lf 2105581))) (node (node (lf 5972877333) (lf 126454307012636) (lf 5972877333) (lf 5972877333)) (node (lf 864795044787617948) (lf 116560715481146) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393756454942) (lf 936845487771353136) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 936849887629803542) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 14227767336) (lf 4228112411) (lf 4228112411)) (node (lf 14295867589) (lf 126457259802696) (lf 14295867589) (lf 14295867589)) (node (lf 131407143526599) (lf 6124985639985762959368) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 792724799788285990) (lf 3178833) (lf 3178833))) (node (node (lf 57727649128457) (lf 123156845821996) (lf 57727649128457) (lf 57727649128457)) (node (lf 13691871426) (lf 1130507969201946632) (lf 13691871426) (lf 13691871426)) (node (lf 1657385143260479536) (lf 1071957875511640072) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 85769020735495) (lf 1044946171204403274) (lf 85769020735495) (lf 85769020735495))))) (node (node (node (node (lf 1597587) (lf 981886979388424203) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292772) (lf 1035930175722176564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886871749) (lf 936825696159399948) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 7084387479601361141788) (lf 2214731789) (lf 2214731789)) (node (lf 11437512780695877238806) (lf 9150503894947532996662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122059885166742) (lf 137999447425056) (lf 122059885166742) (lf 122059885166742)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 123151745187880) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691323553) (lf 9150485886046581620800) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345375905) (lf 1130517868430622782) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 8560226083593100328986) (lf 3473717) (lf 3473717))) (node (node (lf 123158188531868) (lf 1116987273641361452) (lf 123158188531868) (lf 123158188531868)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 675614716802023432) (lf 8121032777) (lf 8121032777)) (node (lf 3490145) (lf 792726998811541546) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 1035937872303685684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 138001058529300) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 6272586616372495335436) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 7527172387765978988572) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 12214681654) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 138001058676774) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 1044936278552674324) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 981886979388424232) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6644342851) (lf 9150593972437638709312) (lf 6644342851) (lf 6644342851)) (node (lf 15638225093) (lf 1130531063107223622) (lf 15638225093) (lf 15638225093)) (node (lf 3375425) (lf 7674728328156437577760) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 7379562415175108132908) (lf 15235113123) (lf 15235113123)) (node (lf 99135754527527676485877828) (lf 123159932829786) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 109412288176133265261609002) (lf 6493992579054663139336) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375473) (lf 1071953475720118320) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13422895236) (lf 1116978477548240924) (lf 13422895236) (lf 13422895236)) (node (lf 35737416605737) (lf 1035947767908483124) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1130507970141470742) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 909828289194442764) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 954848890023739420) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 109963645616186) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 1130517867088445482) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 720658409657204758) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 1117002666804314152) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953868501719538221060) (lf 954873079279550536) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616103) (lf 1130534363252768862) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408201) (lf 792723700276658212) (lf 3408201) (lf 3408201))) (node (node (lf 127005875298467) (lf 9150503889449974857772) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249731208) (lf 138002266234954) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076833871) (lf 765686709349597192) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539321) (lf 1044949475108126800) (lf 3539321) (lf 3539321)))) (node (node (node (lf 95118293049477) (lf 1008892084880834588) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 837769593363054646) (lf 12282388643) (lf 12282388643)) (node (lf 12544308434414017740820) (lf 1130512368456482842) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1941693) (lf 8781325800401094754324) (lf 1941693) (lf 1941693))) (node (node (lf 2214764553) (lf 819749693805658152) (lf 2214764553) (lf 2214764553)) (node (lf 11732417495893935570974) (lf 9150566947541339553850) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15034212570) (lf 1130525564072607792) (lf 15034212570) (lf 15034212570)) (node (lf 3162411) (lf 855766398478565398) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 14630469672) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 8486457149184428113996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 7010429355525432049672) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424597) (lf 891813892429758502) (lf 3424597) (lf 3424597))) (node (node (lf 10920940892388331913224) (lf 136350985551916) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 7674728314962298044424) (lf 958563) (lf 958563)) (node (lf 3489988615) (lf 8781695128555888640080) (lf 3489988615) (lf 3489988615)))))) (node (node (node (node (node (lf 548869) (lf 94561490010123) (lf 548869) (lf 548869)) (node (lf 10994736881380117200906) (lf 1008906378532012084) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710733) (lf 1130484879725854732) (lf 59928551710733) (lf 59928551710733)) (node (lf 974899) (lf 936823495189987336) (lf 974899) (lf 974899))) (node (node (lf 112160656171140) (lf 6863008536317934354460) (lf 112160656171140) (lf 112160656171140)) (node (lf 29140480991253) (lf 105565330604086) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960574963860) (lf 1130531060154433562) (lf 120960574963860) (lf 120960574963860)) (node (lf 17248821441) (lf 6051252713483388846100) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323008520) (lf 1035922479140667432) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12953575607) (lf 123157785346106) (lf 12953575607) (lf 12953575607)) (node (lf 53332287299617) (lf 138001998348358) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391789) (lf 6051252716781923729434) (lf 3391789) (lf 3391789))) (node (node (lf 6509830173) (lf 126450951569448) (lf 6509830173) (lf 6509830173)) (node (lf 12027736542807803314182) (lf 981896876067078220) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8781695141208057757862) (lf 8559955857719852957704) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 1044936279760633894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 12885426183) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 918839882200645684) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1044912087619141644) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 8264979100320919928860) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091735) (lf 9150539923744552026166) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1130496975964553252) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 8560036929110215540756) (lf 3227913) (lf 3227913))) (node (node (lf 102265051635858) (lf 900819985864507432) (lf 102265051635858) (lf 102265051635858)) (node (lf 106115557105825) (lf 112163071557696) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 1130512371275055172) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522871) (lf 828753601639006240) (lf 3522871) (lf 3522871))) (node (node (lf 3422871587) (lf 8264961094718503436332) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964745) (lf 1008922871877861460) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712016103) (lf 693629115311538184) (lf 16712016103) (lf 16712016103)) (node (lf 3424615) (lf 1044928579018358826) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 774704900767809564) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 1008918473160097844) (lf 1450151) (lf 1450151)) (node (lf 53331750395977) (lf 81372115566612) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 8781343810401557757964) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 900805694495195164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8043645209526441345082) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 1130517866820010022) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408153) (lf 891794095985967124) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397517) (lf 12482723880) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 12885770304) (lf 14161584323) (lf 14161584323)) (node (lf 15906709669) (lf 1071967769841221706) (lf 15906709669) (lf 15906709669)) (node (lf 3522881) (lf 1071944679627096096) (lf 3522881) (lf 3522881))) (node (node (lf 10773096719422698307588) (lf 7527172396562072010796) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035271) (lf 136354072559706) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742797) (lf 6494001586253917896712) (lf 7315742797) (lf 7315742797)) (node (lf 3506545) (lf 909834889216999492) (lf 3506545) (lf 3506545)))) (node (node (node (lf 106507) (lf 7379472334386467536924) (lf 106507) (lf 106507)) (node (lf 4362477609) (lf 1117015860944044084) (lf 4362477609) (lf 4362477609)) (node (lf 1794259) (lf 1130525562327777302) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 1044912086343942156) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 9150566931048665137180) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9150503897146556252218) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 101166881873968) (lf 14832804045) (lf 14832804045)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 1117004865827602472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758931139) (lf 9150566955237920948296) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 6051162634893771505672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 1071957877390688292) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241189) (lf 116559775957036) (lf 57727112241189) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449944113) (lf 8781442887394336833544) (lf 7449944113) (lf 7449944113)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 12214255668) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 1130493675819008012) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811091) (lf 8781695088973470040072) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 7822239228152575868956) (lf 253969) (lf 253969)) (node (lf 1387172460461588500) (lf 8265042165009354391606) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 1130496975696117792) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 7010483405318030360596) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397651) (lf 100059182432296) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356162593) (lf 136351925076026) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738332016672) (lf 138002669437008) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 828753601236353050) (lf 3178801) (lf 3178801))) (node (node (lf 6510092321) (lf 16643981352) (lf 6510092321) (lf 6510092321)) (node (lf 15503794375) (lf 1008918473831350348) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 6051207670890045292552) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 7674728331454972461094) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1035933474257109044) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 720657312494387220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958549) (lf 8559955859918876213260) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 7379562406379015110684) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1130507971080994852) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 765693306419363860) (lf 3244301) (lf 3244301))) (node (node (lf 119859250946194) (lf 1008906378532012072) (lf 119859250946194) (lf 119859250946194)) (node (lf 9445602264933595545776) (lf 9150539929242110165056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024035) (lf 138001863344196) (lf 6913024035) (lf 6913024035)) (node (lf 3473723) (lf 828759099197227040) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 7084387488397454164012) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 126458065109076) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 828750301493461000) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391851) (lf 101166881636400) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 864776894657396764) (lf 319495) (lf 319495)) (node (lf 1564843) (lf 13690830900) (lf 1564843) (lf 1564843)) (node (lf 101553310987325458780586000) (lf 1130488178931875862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988130267224) (lf 7674584201973245181964) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3557007381) (lf 8486421093999130017820) (lf 3557007381) (lf 3557007381)) (node (lf 34638576115739) (lf 9150449853951027707962) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410684874907) (lf 1130534359494672422) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 936830092259754004) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186389) (lf 105560230330408) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235342531) (lf 8486421118188385828936) (lf 15235342531) (lf 15235342531)) (node (lf 129757943185572) (lf 1130525566220091472) (lf 129757943185572) (lf 129757943185572)) (node (lf 3227973) (lf 7674593222366639472676) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 900814490588217388) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 136354475212896) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 7305658325498614562824) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 936857586492899398) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 9150359765465805717532) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 868404) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 1130493676758532122) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 6272568606372032331796) (lf 2056429) (lf 2056429))) (node (node (lf 12215050386) (lf 9150593952646429409308) (lf 12215050386) (lf 12215050386)) (node (lf 12953559213) (lf 8486457139288823463994) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 1130511270421233712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 765694405930991638) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 1035944469373550632) (lf 4228128799) (lf 4228128799)) (node (lf 14295834821) (lf 9150593976835685220424) (lf 14295834821) (lf 14295834821)) (node (lf 135805324288199) (lf 5682263782215928414216) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440973) (lf 828755801064947750) (lf 3440973) (lf 3440973))) (node (node (lf 26940786647049) (lf 119858310889516) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1130496974085505032) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315529777) (lf 936849886690279432) (lf 7315529777) (lf 7315529777)) (node (lf 3539325) (lf 8781695121958818873412) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335429) (lf 864793387331960839) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 954865381221548084) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 1130507969470382092) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 819740901202378780) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 7822338321638029361206) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 1130512368859136032) (lf 14966907031) (lf 14966907031)) (node (lf 3318163) (lf 8781370836397368541204) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 112155286732840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025113761) (lf 1130511271360757822) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375413) (lf 101165405241370) (lf 3375413) (lf 3375413))) (node (node (lf 12886220956) (lf 954857684640104492) (lf 12886220956) (lf 12886220956)) (node (lf 44535120453701) (lf 126457528238156) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 828744803935240200) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 1044926379995103270) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 14630469643) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 954873077803057204) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1130496974890811412) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 6493929530858903093260) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 864776897476165660) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 1130534359360454692) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 855785094202769428) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 12214255656) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 9150566950839874437184) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1130517868967493702) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 1071957877122252832) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 837764095804915756) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 8486511200076538052698) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076801067) (lf 8560009900915381501960) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539307) (lf 8560145030894435418160) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4899282953) (lf 1008892084880736284) (lf 4899282953) (lf 4899282953)) (node (lf 1958079) (lf 1117009263874179124) (lf 1958079) (lf 1958079)) (node (lf 15034097868) (lf 1130496975025029142) (lf 15034097868) (lf 15034097868)) (node (lf 1153058410315186360) (lf 792710506137124876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46732801187861) (lf 8043735265026314502172) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 8265042167208377647162) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 1130511270018580522) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326235) (lf 693636811892932630) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638229) (lf 954873077803057192) (lf 103914654638229) (lf 103914654638229)) (node (lf 46734412161093) (lf 8043735289215570313288) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 138004279394392) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 765702102512386084) (lf 3260743) (lf 3260743))) (node (node (lf 10847144912192706764806) (lf 8043699245025388494892) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 936859236700815496) (lf 137998105485324) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 936859785516154954) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000833945388945089052676) (lf 900805692213329948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 7822257256844736544822) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623812) (lf 138001058578458) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105565) (lf 7453160227091591118868) (lf 2105565) (lf 2105565))) (node (node (lf 2214780937) (lf 10469851164) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 8265123232001670463546) (lf 1564735) (lf 1564735)) (node (lf 1576312652513787934) (lf 1130517867491098672) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326247) (lf 101165136805910) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 1008926169741606952) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1117002666804592712) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 6272559592575707807752) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 8560081975002093977638) (lf 3211601) (lf 3211601))) (node (node (lf 10920940892388331929636) (lf 126455380754476) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14631403723) (lf 1130511267736879112) (lf 14631403723) (lf 14631403723)) (node (lf 1657385143260282928) (lf 855758701897170952) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 85769020735499) (lf 8781695125257353756746) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 1597603) (lf 12482723847) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292748) (lf 102261695397940) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 112713566560397) (lf 936825696562053132) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 7379535384781250838556) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 112162400469046) (lf 105015777091763) (lf 105015777091763)) (node (lf 135254830104726) (lf 1130525562998865952) (lf 135254830104726) (lf 135254830104726)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558611) (lf 126450682724392) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197744817) (lf 109964048269376) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942032) (lf 138001460691006) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506485) (lf 8781587012478017601562) (lf 3506485) (lf 3506485))) (node (node (lf 1335331) (lf 11543150636) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8265123246295321624660) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032745) (lf 8559964864919107715080) (lf 8121032745) (lf 8121032745)) (node (lf 3514795) (lf 101166478983210) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 868359) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 109958276907060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 1130507970007253012) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 6493947545257412608012) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 7822320292945868685340) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 136351656640566) (lf 12886417590) (lf 12886417590)) (node (lf 52232909840411) (lf 1130507971215212582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 1071957876316946452) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 1008908577555300392) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 123158187999296) (lf 5033746499) (lf 5033746499)) (node (lf 15638225061) (lf 1130534361642156102) (lf 15638225061) (lf 15638225061)) (node (lf 3408193) (lf 891800693055733792) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 8043645201829859950636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485861384) (lf 1035947768177016922) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288176133265261412394) (lf 828752500516749320) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408241) (lf 8781695110963702595632) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13422895236) (lf 10469310492) (lf 13422895236) (lf 13422895236)) (node (lf 26941055115281) (lf 119853881704500) (lf 26941055115281) (lf 26941055115281)) (node (lf 1745107) (lf 1130512368188047382) (lf 1745107) (lf 1745107)) (node (lf 1007723) (lf 936849886958714892) (lf 1007723) (lf 1007723))) (node (node (lf 116558702747794) (lf 9150539909450900865052) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 8043699252721969889338) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 138000118513706) (lf 14832853149) (lf 14832853149)) (node (lf 3490077) (lf 8560009908611962896406) (lf 3490077) (lf 3490077))) (node (node (lf 6936696433977169445004) (lf 13422362664) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868503918762827780) (lf 9150539933640156676168) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 57731273252903) (lf 1130534363923857512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424585) (lf 8560081973902582349860) (lf 3424585) (lf 3424585))) (node (node (lf 15503646887) (lf 112161729380396) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 138003608412254) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318350) (lf 828759097586614280) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3187075) (lf 127555697705048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112710479093893) (lf 1035913683047710748) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 9150422830154240180278) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486509076) (lf 1130514567479771162) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1810621) (lf 6051225691885624573972) (lf 1810621) (lf 1810621))) (node (node (lf 5972959253) (lf 837764092583575592) (lf 5972959253) (lf 5972959253)) (node (lf 1432179870104240158) (lf 119859250413626) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1843297) (lf 1130531061630828592) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 909809594007109654) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 1035951066443415592) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 954875278302806092) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7231790284410349322248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 909828290939273254) (lf 3473749) (lf 3473749))) (node (node (lf 1400875) (lf 900819985864507444) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 137997836812296) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 882780299661443080) (lf 958547) (lf 958547)) (node (lf 3489988619) (lf 1071984262045827160) (lf 3489988619) (lf 3489988619)))))))
set_option maxRecDepth 524288 in
private def p38113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f605480a517d145ee31882892126192a8bcc06d21fa44428bbc24f015202b4052809f191e33745f78c13063200d402e808908a2066a8bac24f214602dc61b90e10262013c3338319028e0c2c6098291005601d4355868d0dda075c2ec89faa2e305b40b98c6c9a23199463b91711a21303e10a8c0ea2e700dc02e5171a25a43828b7ccc50aca34d2388c71100f145b63f086aca2d7331c8668c10a2d319946388c7f0aca416c63e501d8c2a19ac80e87caa2cf34dc24b8d4ea2cb306424b8c24a08b41145f451638bb22f128b0c03f0109457e1e4914aa2bb01ac02781a5226a0814377915b8fc21bfa889d1130de145660ca8334a2af013c89a515582d604d48a9c09900ee454635987df0d55453e01a8084a29b199c585514b80ba45263398671006a00dc0b35107887a110469a46998eb6026434c86bc8d2f1bb437a868d0d2e1a8c3ac9106a28f1a4c8a2c6b70131450e2f48cdca283026435986b70d1a1a4c3518755220f441c02c513f81320e1435b913d8f9e1d5289dc6f50f2a1d6289cc04f00a2330a89bcc9f2182344289ac1a503a944ce67891318aca44c2866c665219944c619f838aa257199c148912b061544be0a38c90a25b065427e512b863233aa894c665087a1104893ccf320b633c2892d05b1a75448e3328437088633748168ce0a24302bc05990a318e5447e63e905b18fd447601c9040a237016c01b8039186544662f48d0ea22f01d413487118d5a1f843885115806e016a889c7cf0d6d444604c86b70d261b04075510f8bd22ff238ac6970e2944362f48c62a21717a4640510982e605dc6335107800e0e12882c5a900bd440e034806b18e5440605680a517f943fe63a817318b143f6639817318ad43ee0aa90b88d7f1f7c35f46d38f721b4a87ac6670402251a859c5b9131942b612490dca14342b485090b30ce619bc12d90dd849e08ea86ac04f0cce026485d86b7061a1a4c18586f10522074a868d0d50dd9433e12982b6a143433c87a90fb180a428465190d1032e05546268d1501e60a9c63550d1a14243420a3c14721c1433e8508ca30cce433c18550a1a14243ec60250a1a1ba03dc85050fba1ae43d287cc7df0dd943de3f086cea1eb42cc879c24921e319cc33790ef849e08fa81cc3fd0cca416c20f841b1a7e34cc6aa805108660ce41cb90eb1aba13f427f9038a1db1f7c3a850eb886601440bb80990d6e1a4c874c7550705439e04c90e58d9e438e3f086b4a16742cc68a50e18cce199409550df8ce619b4333830b21b3092419a50d7807e016a859d0b3049e339433382491a02085410b8cb7185200fc86b830b0632328c86c90dd81fa03dc6268c6b21b702d407750d7849e339485982491a02085465b8217185200fc04282a718d600fc86b8155194603dc86cc05b1809435e626805b01e6301286ac7df0d45434e1fe83e6a1a3328c867c3191a29433620d83f6a1971a5c37a50c9806a016a3d7c7e70f5d431e15380eea18b1bd404c86970d75430e33386652179430633382a706320c2a85fc1a503a542868508c6aa17b02f409750bb84d2026438787df0d6542e601e8084a16f199421f843b216b34fc82d8d48a167094c1248ccf1a0224340f48c05216342bc02d47c38bea1a7634e87c2a15f19bc30f80390076154a856c2491a0142ae00c801f039942a601d83ce8fc71f8c33550a78ce21884852c36f0909428e3338665025d42861538d14a13f188430b84a0a0e312cc226859d20e142761b5872789ce1212350c6a10e4d42168428728a13706dc0dc862aa13316ac32a464d88f21e04326869f8d3e1f6a84bc1870a15165e31a85970c914256089813ca1271f4c38cc7e70e311a6e3ea869b0e820c42843c66b0a1a421c3f250918c7e1a1415e8658a11f06d4010508d831e0c4a845c3130536422639e87238fe21c8a843c7e70f3142163f88716a0970a2c38dc66b20961c6a841c62d0c99420636e877d8fae1df23c2c7850fe21b62365c69f0d9541fe3c6879f0e6141f63f88784a0f7065429450798dba41de3eb871aa0eb0bc4340507389ce17441ba8428a0e31924284906f8faa1f5c3cd506d8a9a41ae33d8484a0d3005400e837ca0cf06cc0d89056a0cb0b841279056a0c7125c24780c6a0c313840cc505f8172037282ec34b07e5416e1a583faa0b302d406e42e58cce0bac17250578cce0b9282ac63d0cb5414e1778680a0a319041c9504f8f721b0a826c3930adf15a42b7862aa0971f5c3f441b5836606d4315449d8c820e4c24e50498c7a1952823c6190c4a127a822c4bb205a40d2821c4e3085d41061e9805ea07f145c22c503d8cce2c3281dc3d100bd40e61c1844f0ea21f7c3ba44a38946186c24e50378a3a146c340503597f612fc6004515832e066434385150d0140ce24f849d0c8240c2814c345205140c61e0902f86860e4a816c51709f940ae1e48392879f0f3c02e5029882a0fca813c66b06221f943f3873ea04b18dc25b864ca04713ac34050218cc20f842e3901f898619ac3c2901d8fe21f8a80dc6610b9e087480cc66b0e161f143f5501789c61a0280ac66107c21322809c0bb018a058a808c0c50251403e31685a30966193a806c62d0c6e1932805c46308ca0082804c5cd04c617ea803c66304f20be416950058b961032801c2630b9a0872324c62d0c914006224844d1721) (ReplayFast.packedGroup 6 0x39c0e090c11415039e394873d238e039c1278a85062e2634339865d0cde08ec50589a90c6209cc0e1918481cf1cf48e38a85236e039c8da91c31a22324a5edc1c10a9d1ca68e38a0b17b646ec32e827305aa1ca43f88717051603d468f50dfa1be31dc12490a3028e006c00a90f1039947263328667025e04ac33986710036005405b91c90399472e33986650cda19bc333825b066604bc0a3801b002a073402d823f17ea07a41268cbea39308b40b447f58fea32ea3c3c7e70f0d46e62d3854e98630f1c22a4091a18619cc33886650cce0c6418b90a3025600540b4825700b601bc8dc80e9186202445f851b998a246e407e8be4a38f09e453786310cba0b5439487f10e2e19c43108a6f0516032406991c1890e2eca39ec98d0cba470413c873ca38b18dc325829903d60c428e1c6170c4213b424f51c1931a197450582730e7b0b5439487f10e7a46fe13383108fab1f5c3ea51bd8d7602628ddcc79218631728dcd1b921860a9c07780b5185946e66279179185546de62d90c318ed1dee3f3877aa36b03c463b9179187946ce3188273051546a618691a9207946be33391aea36340b488551afa3522b328d6cc7118f2188c30b8667189e0aec14a91a914f946ae18b8c76a3532af417c8b46a34f081c38087cf0de2469689a91a38aae17828d0c2730511467e68d843d1a49467633382112337006c85151198cca199c05b814d025930c607b80f31862051c603409381262432689cc730b7231fa049c25704a642840498cbd03c607a40f58cad17e6344c88e9118a06b40d45f340938126095c3fa5199887e10ec8c5519381e230d28bcc0b7214545d60d781cc981745d48bc8c070266302a8bcc139026a30b28bacc3118da04dc60650c18c6243028b8c0f117c5435607085490909024e12b9045012643548519123802a016a87ecc9902da318286ac05b002a452487e90c721a943f618c8196a18309cc8c2409393f6411404990c121aa428c00d8015039a463c48650d5a2e2313c0b58c50a183411404990c3218205ac86a8be8a18343545f350b3991e05ac0b68c732186315a049d0450126023c850824f218242cc87e8bef03d245d2859c5b9216643560f4890ca16719945f28bfb02e60fec5f3801d2145411612d8090994f0814607c09921c61bfa37ec7df0df9211e6538c0f1825024685880908d231884250468d8bd23502132c441087a10dc60c9107183635041e4825f806a017a048c09121421fd48c4825f04ca10f4220917e84cb42843fa91890122097c054804f04a6093c5f7806b0132025435a86910dfe099413081a500d6199430f8617040a16e45fd917f20b615942c689f684cb0694035821321e208142dc8bfb219a443a12fc24f04be099421e84410d1a03dc630468d8cca416c07b8c5e8bbb199466d905b19b1097e035825e84cb07a4054809504bf03dc62b4095834a435487a898c81231fd485082530cca187c30b884701222fa40f480951932416c2c68c970aca262204ad0b3049e323a048c8472312199c3328319049e0c2c0cb82910262024412f90f10106051c1fb80950bba02948808bef17ce41142dc8b3504ca25e22eed10322f102568818c7f18c22fec05980a5222102463328091012a10dc21e84430882448c8bf85dd0d1a1aac3498d41205a3512349c66507ee30641fe802500ed097e333831906160a44127804f0cca097c1ef905b07f6460400e90a32206026435b86930de2464c0f48bef22fe465e0d2856503b1464e02790bf03ae159466c425f8cce0c641858291049e013c12f8bfb19b602940f4806b0132444c85f51218f9e1bc212fc66706320c2c148824f2312013c0369197028e44842dc825f22f3464c0f48be517ce45de059911084bf1994052910117ce41144bc825f13d9448662b912122ee45e28cbc06d009e465404c86b50d6e1a4434986ff0de2466462b912122f205148cb519980da013c0d290bf0b7207a4102821717c1465e62b8c3701e62fba8cac0a5013e2f828c9d103009e026435b86930de242fc62b912122f2336a8c7c1e303d22faa653c21b042e329a423c8470632065c02d914919170054851484780b619cc3388015006a00e401b90a321e230340b28c8b186231b409b821b03c6211a8c4c2a72182093c8c48c8f01de005405a805b186e03f45f746a78f9e1a9a8c4d0c3231231b486180ef002a02d402d8c2d01fa2f9a8c4d0c30ce619c4333866501de005400e80b500b60fec0b1919323122f8c8c78c42a327199c3328be91932463e0f485b9128625e4089885aa31303f407f8bfe8bbb013c35986ed013210f4220917f03d244d42ee898ca2ff19945fd905b17f11fd685082530cce46248c7917f054e4304185830d049e32e407790c318e232340b5918d0ce619c4332801d016a0fec61a8163198a04cc2dc87f511ca026425f86b319961a3427e86e309fe064a8bfc253231e4624850866518aa45fc0b6817b191a332c81691918bd2331a8c7c06b049e32e28bfc25318aa45fc850918d0cce463c646831906160a44888518f81f233228c6c665087a11048c5ccc520b6330a888c04d22214626052809f17da4324608517f815e02cc8bf5187815a02628c2c289210a0b528c1c7f10e5134f62ae85651a794606052809f220243345f0517fa14631c260cc66520b60fdc60c841b1a6d)) (q (ReplayFast.packedGroup 6 0x33bc0d281e903a9494625f817700d2012c9178cd10bba32e466b809b004a10fc0f49250a49b094412a824b0096336c6798cc5249707a49255209814a10fc2af9208a49706942f0855703aa1bc43e787010e6a080c13182fea477095412584bf02ee01a4332923b2496416c1fd8337068a468c9265251873a48d691a8098a49b05dc034924d198e33dc69b8d2d03d2029421f924f873a4502926c17700d2012c053843521d6330c67881a503d24312925c04b1a8233cc66280a7086a06940f49249a346431291dc251097e48ea923c24919e5491610b91faa487012c920c3a3071148fe0078382a47748ec2ee523d842a024a8a9d153247a095c690523d85a209446705153a47a454c12b921aa2a748f425f8113022a01a40258665087e48fc222825723fa454c68d523f897e48f433886650cde48fc1fb83fb066e0d14217806f04ae43ac8fe523f84ae346a91ec2d1247a094490c523d85a212fc089811500d2012c332843f247611141288cdb245e454e1fb809b004a0ff48a9523b897e199491b83fb066e43ac91cc25119b943ae03480a7074643aa91bc25119b548d635b86a700b148ce61290cd1a9d48c661490cd1aa947f66908d1d182e12fc8fe522f99c2304c66e84bf219a336a916cd3f192e441c21b8135183148ae62e8c6124160fb2914c6b90f721e446478ce109ea140c66f52278cca199c912c2d115fd1af635e8098a4470b44333920ca443319c25f8c60a43f357425f90b4a43b31ac21e8c60a16b199485a521b8cca3464690905b097e346a90cc5dd097e338290bc50509e948561fe83f6a427141458352119866344e6898c8887db16e41f6520f8cca12fc474489f826a227a906c5b91619482e168800f002204741f28206a41307d41d4914180964502903c2d115a148161c1839d1a6530f619b8345187a0e0a8bbd17718ad480e82d8d44a40309841318952a20f441c69f84391a9147fe3598098a3fb433468d51fb861e26be16889aea3f3440c63981a52189447e332843b087e447a8fbccff0ada33c28fac665087610fc68d905b1a3144968928d44a3e70c3c59c51f1897e2ce28f7c4bf09f147b63328cdb097e2f028edc56523b547ae2dc8bc4a3d3199432e866705a22bfc1808b0d097e12f42db85b1198a2f748f3c297052640728f2c5b915f5431686281d4a3af199421e844123ad1f363f387cd0c291ac603a86b10de94766332866723b20be457f51e38cca2ce28f0c04301b92ab62ed8aaca33319948cc51df81ee32628eec0f71945476e1ce8384a16f110c85b5113a226075a8ecc665155d475e64c905b192d47563dc8736a1c7004c04c90e30d1d1aee35d82030e0b1e5438251d3a3a632228dbc1b1236d474e1688ce48e7305d403487388e9f1f3c3a751d1816a431a3adc73b0eb5473e0aa90588e730bf408b86d58e721e5436a5151a2a202628e6c03f044e472e0d881cca3931ad404c50e585a202648728116a38f33441688ceca387344418a51b78cce088c10851ad808645d28d5c6a70d5d4356168820298ef01ac1014c338122237461990d518ed466e8c28098a1ab430c33986230c2e19bc0a390f32355322e85180b702d130ce46e90c321aa322c6298c770cca199c095814501e630ca645c8dd1916466c0e64c2b820203ec61551ab85760934123823ea1ab23744c681c118ee051c6498a6f038627ea649c6730cde321e121824504811cae3f3872a98ef237402990c31939237646e8c2d1926321c63a8091131a07a463b8c7105562a165428c4e990f2374616911517ce321c8d58c870122188c30b824705660ca463681031905321e12491b7190e2374616898d0ce218841238c71235a079405a8c6f008643528e0c7050d631e5435851b78c2e19b42c78655059231da8d7c22d22c1464e1248c7491bb23746378c6917ce441601c805a9a231f543a04c698202320a46ec091131a29bc63b88dd17ce079463882ab01e6313a46ec0c90ce2188452a848711b929568a4805a9103237452a80d11101237606780d311b930f61ce8c7a812319cc3388d11187a05fc0488c2d02c623dc0678a6e812326340488d11187a2af486191930cda19cc8d491af05ee05fc19990a3002a091c62a81d117a2472462981e503ce2f948828c68a32719b433991a9235e0bdc0bf8333052a091c8c951b58c9645e633587d30fce1f9286fc71d0df71f1437d4c3d812246a48d782f70ce619b455e8c3d066631b48618c51052a091c6464c3d9a2202448d491af0ce619bc86f8c2d2186051c6158c07052a30f461a8329049a30e461b823f042e27ea86fcd110ce218848e080d314dd04b600a803502d204b2688d1791a21327686f8c9ca30b1ee435c50dfa1be31440818be4a1bf03ec07c8be8993b319464e80f717fd344686d8c4f150a324e88a8be6950b03ec641473d95e20344454464d8c5a1174258864c8d3f1a7c3c040e7a0de142a048c98d01ce02448dd8c791a0a45e461f82bf01e21cf41948c948e7b199c50f86730cda19bc67683332396051c6578243038626da048c98d04a6092404890df197a33ac0f18cac8123199c0738a7d143e0c2c4c6873d0122199c339867118ee30b418c8163019e22a239ed17918ee1ca463a873d18de078c1298c708e7b45e43948c7504a6010c63881e900b62f9a394c667062e0c2a073c65d238e) (q (ReplayFast.packedGroup 6 0x94465c85e38526315a2dac25119b115860259237067e0e0c1d3825119bd0a4e0598295222101ee332915300f60a4c82d8d3b0bc61cdc14b8d210ac244240b591368ac335742b0844100d2012c0d282490aca16d486242978e6e01a40ba82968e6f026c0539232852f3574332905b1a76110402580990d661f7c355829719fa17a46a790cd228e309214bc66520b60a5c6ae8d3b0882012c04c86b70f9e1d541238d5d1a7611040258ccb0aca0e222f1d15300f63574332829320b634ec220806919c2093466585650e6e093c69081750bc51cde03d8ce1014a091467e45e3849a332c14b866520b634ec12291410b6b07a467e42978cca416c69d839d074634c48148d4e8527454c03d8d5d1a8a0a4c0528cfd0492348412282968ac71634167c56516110a4e8a9807b1aba35141498d21049e33842dc82cf0ac3094c66542cf80f6092467e81e913190a4e8a9807b1aba0a4c1268297a4463382149d15300f6357421e806902ea012c04c86b50fc21bfc665829319c216e416881a5040d0a4e03d8ccb22a6357421e806902ea012c04c86b90f721cdc2608bdf0cba091467e81e90bc60b3c180903d052e0a4c2da901c859f178c0348175059e06a42b18561203912f63e7875522610bfe2b2838a80f7454c694807b097a0bfc5eb809b014e094c8fe4bd780f6454c69484bd05fe349485b817700d2012c33280990d661f7c3558bd704a633b42f4914723f92f5e12384bc85ff05dc03482d1048e2f5c33283fb068a0cdc00f824703fe416c85b804b0ce619bc333809923b61adc35c87cf0f721d5439b920506020bfc8b590cd047e26ec917921504c633c2917c2910aae078290ac04b070a098c1ce8ceea2d7199c8b58cf6a40b199c586866520b642dc02585d90bd2490467851dba16e012c04c86b90f721cdc3338d0105fe45ae1338946a28f085c90a923aa1d7009c02c44bd80f634a48a9916b21d6029404d80a723fa092425e50eba2a634a403d916b1a4a19941fd8345066e416c85b817700d2012c04c86b70f9e1d548ed824921d6451c2b287f4a3b7454c692804b243632fc8ed8d16a2d719941fd8345066e185c82d861f0b1a42dc0bb80690096199c16892050132026c0538c1924622c2c2b2916aa40b185c30f858d0cce490c35b87cf0eaa42dc02592051a7d1fd63fa8cbca1d73464661921319e101ee03d90eb049a094c66a50eba2a601ec6928d29216e05dc034866521d6093c12283fb243632fc67683450aca02940f4924f1a2d34968508d2480f734a48a990b702ee01a4025866507ee0fec1fe8337068a01ec12682472432335c6688029073a029404c86b324431f7c3a5c74b06b501ee694866507f6007c33390eb048a084403d8bd7814a029c25ed255219a33da03dc21322a6185c3328d2920b6187c2c683fb068a00741fb84bd216e05dc034804b0c42026435986b90fbe1ee43518737234e488422290cd00f60c0414880ef094901ee034804b01321acc3ef86ab0cca0fdc1fe865d02260b3c03d869318222f5c60a856503d206a2910c6710cde199c2178083248e48828d3c04b199e34fc6808d3303d200a41ce8058a1d734a433283fb066e454c90c8ce521d6469c04d922ea48f044c921cb0d0bb22c2a91dc02500f1488647b85d911e9469e8a990b700d205dc02580990d6e1f3c3aa86b30fbe1aac30b86651a52416c30f858d0cce486465c85651616044c921922f004a485403b4d29897e454c85b817700d234a466d91a71a36094c124923b2495469e25f8d2919b6454c85b817700d2012c16891a7048e33cc05280990d721ee439b879105fe0c341878c990336479e27f84f6a34f454c25f8d491a52336c16890b702ee01a40258cc5034a16dc04c91a705220a5491080ef016a350c0808c42a34f012c18087350f9e1bc402a81d28b6f12fc662866705a22c342db85b117ba12f40bb865d0d721ee439b91e7060134a68a984bf216e05dc034804b049e09341228d1b198a33cc05280990d6a1ae43f087b90d9e1cdc694830105fe0a4414a830d061e488464c819701de04c405781169a53454c85b806902ee012c25f824519e6029404c86b30fbe1a8c1268cc503d235241278d1b234e2f7425e865d059e06a42ab916f206234a401480590762350a0d4c0990d6e1f3c37890c503ae06a414b85e3203948ee0529246a34f454c25f90b702ee01a40258d41014e026435c87b90e6e48ec66d91a71a36094c124924b998a33cc909c1e90129469e25f8d411a92469c1239212a34f12fc8d38d48a47735046a48245242717a467951e99a8219c433686670a4a484c64c51a782ee47a28a9c069009619948a9923b234e416c12883fb1a7633841a28d3100520e749258d4f219a309404d824b04aa33f46658217034a07a410180590d4e1c02925c0690096029c219824b04aa095c67e8ccb1a4207a40ba9234a34f48ec8a9806900963514125825504ae094467e8ccb1a42338405281a503d205d492583e3234d492e0259248a47701a43328177097e092c12a825704a248ec9258cd52436346c67683f7082a0fec05283372346451a925d23b088a094412a824b097e05dc8a980690cca493482d83f7219a10541fd833724a2495402585e10aae451c661924b19e1451e025843f228e494a92ac0a501363052929c04b0eaa1bc41c2839d1982) (ReplayFast.packedGroup 6 0x40e608a80989a9b17a46784d2d84a630662f48cec93631adc3e787550746012c19f8382835345342b285e91975067e8a18cd0822301ec33286230c2e199c17b81110146029404d80a70ac606a4168819f048e30644d8902d1932325c646849704960aec6288ca3052a16e453e49b185ee13b431186170cce35048b38711198e0aec14a824b14fa16e46aa419f80f60444051809b014e26c4052856303520b4402986650c3e185c333837f048e092c0cf92310b1a43341fb8cc7083e159466083d715b126c63328c21205a30320cfc37f0cca187c30b8667049616340cf902d1932328c64685b9059d067e6a08d550b72067a2b1c665192240b467b41a98cca06a48168245191d06a61228cdc833f0dfc30f86170cce158c66341118ce619943378667033e07fc16881a907be416c08889b11a5a091c6788d33183201bc10b823f137534ce21b8255216934b6332807b07f60d1482d8d27066e0fdc1fe81ff021219cc338866f0cce330c696824b19e234cc60c8d3700de085c816823f192e059409a88649a6707a4014804b075e0164697c6a50fc21d341ad4d2d8cca416c1ef81090ce619c433390b5086e306469b806f205a48b40b288ac9363044403d81a9033e0b4422084331a5e095444fc66507f60d1419b801d09fa0fdc16881ff05ee19cc336866f0cce092c69690cd205a114411f8333113e33044d882631581227e3398671021205943338cef182a32441ce889e9a5b01a40258cc719ee34b40d281e900520e7402c86a30fbe1a2c3768013217e02cc14880ef18c534be332807b07f60d1427e83f700d2042433986710cce34cc81c92311aaa0e7481684511946059444f41118cca01ec0d484fd09fe0fec1a2833707ee0ff482d819f02ea01a402580990d661adc3ef87cf0d561dd43aa8d2f1a4e00a408881a7048e33c43498c19042e01e2349c3af089d04460d4866500f60fec1a2905b09fa0fdc1fe8337033e01a40ba804b01321acc3ef87750d6e1f3c3aa8d2f1a4e00a435a87e10d1e1aac27f81a5002604443498d39076e113a697c04b070633061d3839d1a5d06a603d81a917ba330403d819f03522f74168843d08620f8c6a6825517bd407e24b902d1939353633382f70c46185c6a6824b220e0d046678497052a0aec53e4d4d85ee13b433986650c46185c3368667203e125c15d91a9159a0ccc816871101f6353280fc2f70ce6199433686671a6e33c48168c97066634a61878acc97bb199421c84331a8240b464c81031a8506a60cf807b03522f749118cc19a6a125c63080fb1a852f760d4807b17be09545ee4bdf868203ec6ad4bdd80f6067c0348175034e0694149834104962f6634c85e08e23459c63146998096155c86281e903da47da1a0cd3f092e31aa149c17500d20a4a0d4c19f00d205d402580990d6e1f3c3aa86b50fc20b4403d84ed0cba06a49118bdd0b620d041c145b1874e350a1a0c6ff00d200441a082070b62407a0d4c699035209546a441a9833e01a40ba804b01321adc3e787550d6a1f8437f86cf241609540d446998d32067c16886670e22331467981e9128d1c460cf806902ea012c04c86b70f9e1d5435a87e10dfe1b3c0ff82f7241609648d1838a8d331a641258d488d33067c03481750096026435b87cf0eaa1ad43f086ff0d9e482c12581a99a620e0a0cfc17500f601a43328667033e0f7c82d83f707f60ff400f8345035213041268251042209141098699216a330c6788d27086e07a40148c190e2244da34cc66520b611042198d332462469c01491ab00f1130633283fb068a13f41fb83df05ee042433986710cda177466b844108660e746728cdd219a40b42288c1302ca092c6478333026a334418788ae835319941fd8345066e416c02581a9049a094412280990d661adc3ef87cf0d461d548d384c122a6330a260c04b07060e2c1ce8565198106a633283fb066e0f7c02585dd0d3206a20cfc07b0cca15845ef819f220e10dc21e84971a82487481691de833f05d403d80690096026435b87cf0eaa067c1268cdb09821c3e66c84971a511306126833f0353012c1c183a719bd067e5ef806902ea01ec2f182452212069c0cf8d35092e0a4c630419f80f605d403481a70982067a0d3ccc3092e315407d8cc8833f012c04c86b70f9e1bc435987df0e1e0bdc31186170cba199c8a98497057645ac0f4819f0422084c13491a90bb243140eb81a7052a2f640d4419f8d6e1f3c37886b30fbe1a8c025801f033e06c40ea81d30aae0a541c98c53072a43aa8b5ccfb01f631628a9c6b70f9e1bc435987df0e1e012c3338cf103d244dc10982110036067c0e98291052a03bc62f51378cca09a418785e9192e40b469b510980d205d402580990d6e1f3c378875506fe4424662916f19e607a40ea801107154426034804b01321adc3e78755067e0bfc1c183a719910bfe19f804b01321adc3e7875505fd178e03481750096026435b87cf0eaa336c65c910919b2125c2f15109809644c25efc07b0ac219946a48bdf220e10c424b8d5518d640b48ee4bdf99ca0934667817500d2012c04c86b70f9e1d545ef8d3f092e0a4c6354bdf867e2f7c698c3a71ab52f7e02583828ac309542b08bdf092e0944694ccdf01f6315a5efc5b517af10e491b456182ea01a402580990d6e1f3c3aa85610b6a1cde0ba8069092e)))) (q (q (ReplayFast.packedGroup 6 0x16d660c91370bc209442da91a30ada0ee46715137835201a4676817504a209546688cbb1a5b06945ec4c19835201ec332861f0c2e0dfc6968c1904a642842c685e90ac632ea60cc1a91a5a01ec60c824d231247ac6968c19049a01ec0d49142983306a46968069009644dc04c81751832349289bc6b70f9e1d5489b510986fe185c30f858d0cca32ec2b18d009a5b095c0d482551a5a05d48844d2d874601a402591fd01321acc35a86b70fbe1f843e786a30d9e1bfc3aa912b23ba0b4465f81e91a5a0162895c069009606a404c86b70f9e1d5435a87e10d9e07fc03d91c7225547f68fe83a304a2468e0348cb903d2468c8a951fd8352094466851eb82ea47928a1d189074601a402580990d661ad43ef87e10d461b3c37f914323ba0b448f2c5e91a49477603d806900960474001800d00b2098410151898cca199c8b7d1c715fd450e66885e919c9067e0cf8ce4a227016435187df0ea20e0a81cc2d1127906a612381a89a7719943338d3b19c2357482d82d123ca351214bc07b00d2357467082971a8a34e619f83ec9a63026435c87b90f2247f25efc17502ee34820d4c24903512b568898098835306a403d8665049634945568d1920b6346c1229142955b34948f58cbe835306a403d86650c46185c698903904962b54693905b092e0aec90e8bdf231a0a545564d278cca13f403d81090ce619c48838d3707ee4334814902d08a20594693922d1a720ec44604ad58cca13f403d81090cce0dfc22091071aaa0fdc8148451048a33048e98ad4a073199412590b71aba110421e920322dd34c60ba8069009640e412580990d6e1f3c3aa81110b62069c81c81a902ea01a4025824b01321adc3e78755022216c433284ed00a60a4c388902d23124772088c04b17be34c4088503982ea01a402580990d721ee43c8807b0cca199c912903902ea47f603d84f890cf04d490745638aca2f020d4c563197e06a403d824b1a4a219c8f5c6650c3e185c1bf85650b1a2f028efc7530bc71f843b245638ac610cc21b8431049642d22b1c175035201ec034804b0cca092c04c86b50d6e1f843e786cf0dfe1d943aa91370ac62f7c0d3905b092e0a4c91582450bc5158e332824b00d205d402580990d6e1f3c3aa91370d6a1f843b286ff0d9e1acc3ef87750d4613f427f8cc31a7e34e41db844f07fa158c1fb8d348ac701ec034856307da091466c513780960e8c088512ba47e04720d4c07b00d2012c33281a923ee477c6908cbf1a3205dc82d8d1b0496349404c86b30d6a1f7c3f086a30eca44dc19b801122560e548f551f78cca10d42189124a3bf01a40ba804b23be02628f5c3930aae015c86251df8cca01ec33392250d721ee43c8817500f640e427a8501048a337a8b7c6650c3e185c69f858d22c62f028a9c04b01321acc3ef86a300b200148625143a3d6335289bc3ed048a3352895c66520b6346c02580070676016468b81ed03ca348c2a48caea07309146704d0789f2332a658c329032d158e0ba80690096001c905805919b207948db8cb0835301a402584330746092c2b18d2102ee06a22b1c24b074610cc034804b02ea06a604c86b70f9e1d54088c37f07060e2419b833f21d645bc6a4409582ea01ec034800f067e0474168923680f701ec08880950146029405383f10492158a04ad153225606a4332807b09da014c89b9039228602548168d072313125c64e4d078c2e18846618cf109424624683409580d219946638cf71a6e1c440f4905b02e6350421e8095049e33728eecc97020634e289bc111226e34928edc2571a49454e1299038a287092481c512b888a06a4332807b09fa0444338866d226e349421b90390492353424b85290bd201a408490ff18b202cc8959110a26f095c81cc1a900f60444433cd19092e317407d8d1e835301ec08881a910ce094c68f810307e134b6003838290cf06a481c837f022201ec034804b0cca187c30b866710ce34942c684410b621d543e786b7013205ac08a85631a5a40b4646856503d22502696c61706fe187c2c68cc7136315948a643f18cca0fc2433c1111a5a40e40d489b1087201ec33284fd0222042433986710cde095c1288d1d19da346c66a90cd205a0fdc60b823f02ca32542288135042e219a4d8c111136234b61d382571a3d26c60d4903900d2012c4d880990d661adc3ef87cf0d461d541c18337000e0cfc875805919e607a466249b1822201ec332816b04ae0fc668e902d192906a681c8111035209546968d2483530e8c21990390cca01ec27e84ff022201a402591091a4a06a408a809913620fc20d4c61706fe187c2c681a8a2130e8c219804b04ae094466a8cbf19da06940f4903d07060cdc19f90eb1a3540f63ac87950dea468c0ea5039848e044403d80690096092c6928441207216c43aa87cf0d6e02640b5903d0492325281ec665205a092468e45b188820dfc025903d066e0cfc875916f0b620e22875c66507f540f6220804b07060e2c1d38565199140e6088824b1a4a40e42b28249197d40e6025807b0cca13f427f811106fe092c69283a3207a0fc422086170c3e1634034903922990fc6220837f0cca1acc35b87df0f9e1dd43aa844f07060e241fe833707e245ba81ec3a30222092c69284410cca01ec27e84ff00d2012c19f83830ea21d543ef87cf0eea1adc22783e1207a) (ReplayFast.packedGroup 6 0x3cc62647c998c203cc621476599ca159465c4711a37631e43328667025e02dc0798c3e8e1f31f4861812f18be02dc0798c408bbb06a462b45b581e631122d8d0c318ae1994333812f016e06a60798c36822343b4351409582f205f463390c3190901ee65f8d250cca187c30b858d1a3215945df400f8f921d243a38314800701ec001866500aa25f2001c07b0352003c00180952142094c08d81112319025612b800380f619943338095244a000a2b0c30f158d000e0078561216e000c332919f1a4a348482d84411a4d158612a8561001e014c33285b10b6a47d4690901f1a3116d62d8856119c602540d4807b0ce6199431186170cda199c16885b5205a0ccc0d38ac705760c3c24b8c968b6b16d4333866500f602541688ce3199607a449e45b5801e338c8cc81e9012a0b44333807b0cca24f22d8c56119c60254007800300f6042433986710cca10e421f85b11a42346c27e83f1205a433481483f708a2059460b8cc1026a23022d8c00f087e10e400181a900f60b442d8889f17b916c60ff86730cca19bc3338d45219a08fc6128563842e26d22b0c095001e000c03d86650c46185c3338d1d04aa0b4466385611a6e416c6a0843b0e22459c14a82bb14f115860078255000610e421f8d41113e353a0d3d1d923c502560078003035201ec33986650cda025485b811b034e0a5c220843d098240b4693833323ae416c68d830f23c513063329124852f19cc332866d1a4a33946ae824d205a333c1998ca303d20c3c4a541a7801e42dc00186651aaa353c220843d1a4e416c6a0411ba252340204ac00f04a2335404a85dd07be10ec2b08ce0812b10fc5eb84c119c1003e0d4807b0b6a003c04a82530fea19944be409584ae003e2da800300f601a4025866519ae026435a87e10d9e1bfc3b281a7012a046c9138d251a32416c68d85b907da0fac007801107fa046410281310426085c0458c16823702540d3800319ae01a402585b501321ad43f087650d661f7c355807b0cca046c68e8d251a72346c8669147182d046e08d8095834e000c66b80690096025412680990d721ee43c88cd519a60a5c03d870f09f234ea14bc095049a000c66e8cd5034e335c034804b0352026435c87b90f221ad43f0876500f619cc332866d0ac647648f18333205a0a5a2b1c24d00d20a441559176852f13e414b41a784aa025208dc07b244d025604a800319ae01a402580990d721ee43c8807b0236069c683411b8b6a01ec088c66503d225f204ac003012a335c034804b01321adc3e78755022216c466741118006025466b86170c3e0dfc2c6807b0cca158c03d81a90006046c1bf80690096026435b87cf0eaa1ad43f087650d661f7c35185b50cca04448d38d5d205248246a48d5f067e0f3460c411b8c2e187c1bf858d0cca331c2b18d54812b000c66b81a900d202544f5811b1a5a32fa08dc0690096026435a87e10dfe1b3c2da81a900f60b4408e811b001a04c41018213042e08545ec8ca493d727ac0018cd7012a16d412885dd1972468c1ca80690096026435a87e10eca06a403d85e10d32115400890d299af05d40b583f117bd025604a85b500f601a402580990d6a1f8436786ff19ae32fc168811d0236003409882030426085c10a8ca5982245846524cd78d6e1f3c378804b03d2469204ac5b500f601a4025866513d6094466a81750132468c35a8395073a1f8466b86cf0eca40a404a923718330f9c5b2c3fd08a927ae00192388b6b000c0d4807b0cca33dc60c8d331a02094c65d89eb19e216d41278cd10b7225e40f68cff078e015c5b249eb84a632ec68086730cca187c30b866f0cce0dfc2b2858d177e2be469881ff0b72080467989eb219a08fa699cc1905ee175c8ed4c19835201a40258ced02ea026435c87b90f2230646788ced02ea01ec89b84f919f930660d48ced02ea338c03d9109049a3062671c1a900f61994333825122dd3066668912b074e33ea001c1a900f6199431186170cce000c2198437086247dc85a8d3304ae16d4671905b092e346c6628c190ac1338e21b8433086242d48fb807b0cca199c6618d191a6a07a412890390981306615d8c6105a20a5453c45b58cca449a001c5b5000642842f48c188feb07a43fa4c19983206a42da800304a642846a680690212012c65d8ce3013205dc87f849719f9338e35a87e10eca338c698c24f19a1338e332905b19e601ec03485b907da0fac4bc833b03da11246778cff07862d92001cd310bd216d4001824d00d2012c03d8c191a6247940ba80990d6a1f843b286ff0d9e1acc3ef86a3021245aa001cd310b6a30648a1800302ea05cc6718bde800716d469891e51a6217a42da80690096026435987df0d46306469890b5199e07a40018059076e356a001c0690096026435a87e10eca1b3c03d8023000e000c002802507ce04648c48c2907fa04c4109808ca31301a402580990d6e1f3c378807b03d242ec0e9829123b145ae85a8ce523a6482c8ee844907cd450e2f48d3e9a6306a460c8ced19e244dc6988cfca26f125c8b54d3182ea01a40258d308b6b095c12a8c190b6a05d40b98bdf1a32338e24b8c5c8b6b30640d480690b6a32fc1288d2d19a916d6034804b183244dc04c86b50fc21d9437f86cf0d661f7c35181a900f619942f085b505a2477408e800f001a112434c83e72315)) (q (ReplayFast.packedGroup 6 0x2ee2260c49706fe1b1488182d10e1e488c6628c990982013c85b922723d216dc1e4809904be027460d470f892e0dfc90f92268b630b3c2d882ff0ddb29540cb42ff8c46185c17f45b18c2e187c2c682cf0cce16c468d8cbf1a32349455685650b722c240898a5511e516c630b861f0b1a0b442d88cc51a6a26c46a445b185a2185c30f858d0ce2199433686670dda13f429485b10e1e16e45848d3d1986156c666470f8c2e187c2c686650cce333c69f8d5b1abe0e942af8af916122b641f0845115c51bb61688667241a357425f92268d8b344c46e45b187a642bc02f42cf8006199430f86170cce2fb45fa8bfb180a0b442dc8afb206a125c2c682cf17f10bfe19482b3052f448c07741a9897e000c3328667244a2fd204bc00317d202ac5fe4095a206000c3328bef19b632e4027824b19ca10f404a82970132025c0018bef18e619c43368ce10352016c03191490792147c0cc429799b6339421e8cb9009e1adc35c87cf0f721d543c882ff052e338217fccdb19ca10f48f78c72812f40b404b8cdc8353187c30b8cd90b1a1d948f6409599b6092c672843d1972013c0018bef18e6440c64781a90132027404a41a999ca10f465c804f0d6e1f3c3aa81a9052f125c66c833f0eca0e2a0d4cce5087a338425f922880cb00ec0324097814202568648c128007025412986650cce06a434c80950006025c1278c72812f1d440018c7518e207a433281a920b631f41ef8297012e023c04a8c330096187c30b85b1214216348b490f5120e44d48788697219a0e8c64041a9812a093c3328667035204bc00a801b21861d4404a8003186616c485085dd05fe051c8788093039a211a17fc297000630cc85985b921f90a5e04a82ff04a60a5a17fc6c501290a5e17f86650cce1a6417f87510cca416c04a8003009631c463e8c7503d20a5c85084410aca093c8fc42ff812a094c04a82ff0d8b1b141248c448d8b029404a800323250bfe17f8095000630cc2d885db214116c612b809485ff025412782ff00d601b466d42ff800630cc3a880950352093c12b85dd214216c42dc9213198906a604a824f04ae27aa04ac0030e221d4400186650352416c17f824d04aa1b140b7809509fa427c8618c75191231b428b910a8d8b199482d80030cce30dc33286670d32000c0258c7522063224052844101321adc3e78755187a43aa17fc6650352416c3a8800300960bfc047809721d6427c19b8345218631ec63a8c7d18e2330401481e922250bfe33281a920b6000c333870f0ea206a4332866705fe1a6609785b5803a0fea17fc29707be000c0258c8918ea31c48b48441014a07a4875834518f60e748a986970016075214bc66520b6000c025825121d600741a290a318f631d463e8c7118e600a41ce80a503d2016435187df0dda46920d4c5b5052e09344f586650cce04bc05b90c30f9216d414b824d13d61994333812f016e430c0018c33049a06a214bc2ff0b6a1d4400186650d32430c14b817902de025462c8c6b18a240b488642978ea216d417f86990cca199c09780b721861f242da875105fe1a6486186230c2e0aec0018c330d8a07fc3fa811b087610f41f18431052e35523fad19d0cca199c09780b7188a430c44f8c4b188601b402580990d6e1f3c37886b30fbe1aac1098003186607a485d85d923b243140eb83e1000a068414a807918a6089c60446c597ba2f5a34cc003191231d463f8c7d18e201b421e869902f2025424b8c4e8d3307a405280031866012c04c86b30d6e1ae43ef87cf0f721a8c37887910d32313c14a85d915a91a660f480a500061a6405a8c6918591a660018497190a012c077829103a613dc6418005096a016217fc5b505fe093460c89ea83531a440d485b90fe91a4649e8c6a8bbb33cc66885b91a010bfe3a885b505fe185c861837f0d210bfe1bf9107000619946448c7518fe31c417f816f012a46c463642ff80da000c63a80a505fd16d612a8c410ea219943338a85218604bc05b85b502f230ac63245b58ea2310454290c30cca199c09780b7188617843328bd90ea2310454290c3188a199c09780b704a202bc025855718be07a42ee913500d6069437a86990f2a1b142da8c6118c70a5407545b58c46185c15d8751000630cc33986650cda10c41f185b5034e40b41994c5f8ea2312e62c80f318712f663a88c41150a430c3328667025e02dc621875118822a148618c450cca199c09780b704a217742f087c9034a01ac34c843b18ce03cc6254a85800631fc63e8c7117b2125c5424bd98006094463981a500da31d40528095190a447c5ec4c4186fe3104861909e988b028c052912f24a9310e62a80f3186931060018c7f04aa0cfc21c8751000631d463881e904a231cc0d28c8300960e9c5dfd03d070516d62da8c628ea3091c00186650cce1d445df905b186f0fec63e801d025d2efe1258bbf048a30663328667025e02dc8618bd70f922f763328667025e02dc8618003186616e42ee4bd78cca199c09780b72186227a5dfc24513d51d461258003009619945df83df07ee0fec1fe801d066e0d148518c7b191245a4014839d08820e2c9108750977f0dfc12586170c422efc86184a0977f0dfc8838003009632246388c7f13d6159419f91b7071631bc3ac81a103ca1e5437a81d493d7000c908493d8b72315a44fcc6b0feb) (q (ReplayFast.packedGroup 6 0x1ae404c8439068202cc63144bd89fe00d40c981311026021a1f2c4ed02ea01a433986710cca059427e84ff07ca323465191d7181a013c04f809905261adc62887cf092e1d548988c9687cb05d4034830f015212f460881350fe60f9225ec17500d2013c1f28135185210f4149809918121adc25e916487cb1994388418d8cda19cc03883330352063486480030cca2fa481a91f2831b19b433983330ce205941f2830f104e06321f2c6730ce205941f28c9f241e4454605418d861e1aec21e818d0ac2309235dc6651aba30a425f813511650f960018be907ca300208dc66d0ce60ccc65d8c9102363404027818d19fa1d94027817500d2305404e80990d6e1f3c3aa829318b2125c899418d82ea01a433284bf1672063c0c685dd89ea02648c287908ac701c40d482588ac304d445d45258006199c6028bef17d216e41688d2887c7199c2ee91c7161906a61288071000606a417fcbfb19b60b448648cdb19e619cc3378667047e306c10b89ba835301c433282ff0ac240b439b875107c64324332902d000606a460043e385a201c40ba80690ce619943378667047e158c2928217013e26d440489b7097e0f8c6658099034a1aea2b1c0030cca199c81a856317c11d461688665205a000c339866f0cce18845f88cfd097e441411d8cab136a086460a8035011243ec02e83cf213a30e46778cfb08ea2baa39bc665205a05d40018bef19a232e4670804f087612fc864800317de19948168ce100d2304c04f80990d721ee43c88a55033213fc279456185fe01c40ba8069000619cc332866d0cce0ccc2b08bed197232ec64682d1061e02a440b8acd158e0f841f184bf1586026466586b309fa1f7c27f84510dc6064c0998135186a304401e805c8ac319b4339807106660bfc332856109fa13fc39b875105a21f2486487f49027114402f47f5800619943338be917fe45f41878acd158e0f841f18ac30526108c2288be517ee2b0424b839917f11f2603882ff0ac219b433983330cca13f427f87370ecb000c8648bf08ea3000c8648bee8e6f013c0ba80690ce619c43378667047e05943a882d1034a1d9439b87c9181a085c04f89b704060f8c60747c98f920b4439b86710cde199c18791fb159a211c1f0803915860f3c21647c98006199c5f4924517c11d96168804f00d2000c332866717e2324460a809d026a219445488a504320f841f191550056446a3a8c17500d219946688c13191e04d404f830f0e23064c45b88b30dce0f8c8cd46958d7202622b0c66d0ce601c41998561219219cc338866f0cce08fc0b2869505a21c4439b84bf193e491461247378cca199c56389b5061e085c60647118cca199c6488c1519fa04d425f88a48d2b19946688c13191e338409a830f097e22ca2b0c0030cca199c5f78bf117d240d4168856085ff01c417f869519720b448648cbb1972331c33986710cde199c11f842b1822100410b89b28d2b01c417f85b721921a52361c431230d1a5633284fd09fe13b402786730ce219bc333823f08561b0c168869519ee308410b89b7136a0f844d94695809e05d403484310e22305461180ad01320a4c35b8c090f9e1a548b2471188620b44027817500d2199c0508401013226cc359821704321f7c65587750072113c368c39500b91b0e0ba806919a2304c66e8cdf013e10c404c87370d6e33643e78695867e0e7c87445b7a19216da348c0b1022d16de33986710cca19bc333823f085616dc16885250d2233dc6a78217097e26d2292c6730cde08fc3328667182a309425f852513691a463328667080226cc56f8217097e33f22dbc6730cde08fc3328cd11826338466e84bf0802275c292d105108d0bfe0ba806900062fb45fe8bef17e2013c056843105a2069404c86b50fc21b3c37f82030426085c10a8be117d600fc17f90fb17c602140588131022d0bfe16886710cca19b417f84c18a5213f21f2c86717c10bfe33686710a4a000c3328667206a30045fe8be90a0a2bda167c5d9157901c61228070812b005c02d407ba2a201e2038c61f0c2e199c038824b0d8a05d40b98bdf1a3632fc66a8d2518ba125c2dc858d1a3201ec2b28115161101c688180030ce619c4332866d0cde025412586c5059e0bfc0388bf51a3634942dc8d0507ca130427e85290792017c01b8039006a45246058241195e305c10c886c8983000c5fa837f0cca486c2db83c900be00dc01a9149181623921f2c3290dd901c631186170576199c1688071198a318414a8a8080e3188c30b82bb05a201c433383e5199e315466485b9235232f4566832901f232321f2c295244631aa038c2d10cca199c4098a7914fa0f8c34885b907ca02cc66781a5052603ac36186c10f721f3c34a87030da2004c1018117004601c41098131010a30a217fc095213d0b3e12586c50c46185c04a82bb000619945f78cd519b632e462b8ce5052a10f4167837f05fe0a4c260902d0792323c04e825f182513060018bef0ce219bc66e80a1182600d426084290b630f1402f44c1806a295404342ff8cca486455742cf8c3e185c66c858d0eca2ae204ac6710cda025412586c5059e16c424b84c105fe066c0cb915f0a3d130604a824b0d8a16c424b837f059e19942608d1b192a486c69285b90b6e0f248a5825f11ca1c3e09a8c168b6f348464a86710cca19b42928d1d0a0a) (ReplayFast.packedGroup 6 0x45c40018bef17e219cc337911917c208fc10b89c4840701c486186230c2e0aec3368673034e0ccc15f41a7848e091403890c30c46185c15d86650cce04bc00a81090406024208cc119034d025604a8c5a8527000c5f9420380b6000c5fd8bef0b72092c602419f82362fd20c6ccd30b72345208dc11b00b504b605b8020823700dc33986710cca199c096411987c22a7a04ac295197901c604a8071049a09543624095812a01c41238ced00062fd41268cd51a3619cc338866f220a016c657823b006e00d48a4803b042a30fc60b811b1a2d02568588095023201c4126825500062fc43328c0505261b0208dc42d026e1014434411980e2093400186730cde025408c8bf51a3633b466a82551a4a16e408d818d00be00dc01c8035229208ec4238c0b10d906366928ced00062fd41e9820282370464038809504aa046a08cc66d0ce602541998071049a199c08c8cf31932336c1879206823301c404a866d0ce60ccc08c82ff033e0d04168818d0cde187c1e7805f07a615321a0c66d0ce60ccc1268cd119ca323c18783410792097c1f18c8e868309346688c8f061e0d0467080a9087a05d4881866519b2014404c86b30fbe1b8c1f284bd09f90f966688c8f061e0f8e339867102ca158460943418cca47c20cfc071012a19b433983330232093417f819f05a2063402d42ff84aa01c20c6c6710cca19bc3338037006a452401d8c0b085a229445483e111410466126800317e209542924095848e01c604a807118e231d40018be70ce619bc882834118de31cc11d81e3042a243204ac071012a346c676811902fe0bfc692818d0bd20fc217fc17f197e33b40018bf5031a0fc468f82ff220a32ba17fc431009e01a40d081e305fe05cc62e84971a320cfc1cf8bbe85ff078c0d080ad0862013c924418d997e348425f8ced00062fd48828caf03c60d046768caf0ce619943378cd5047608544824119812a01c468d8069192a05ac08c919f05fe33b464a80a9197e013c04c86b50fc21bfc692800317ea046c1f1818d19a90f8e0018bf5034a16e41028215042e32bc86b8c1685ff349467682038bce348a0c6c6730cde199c1e9911d00be005c01a82430421046e6928ced0bd2347208ccced192a32fc08c811b031a10e41018d18831b09440c642039a3e125c07c8c5c831b3354054816b009e01a40c68098835300e402f418d8d6e1f3c37886b30fbe1b8c054816b00062fd4332818d09fa13fc25e870f0325046e33886650cda130208ccc9502d619b4339833300d2348421d84bf0232094467680a9009e026435b87cf0de2335408d818d809e099c8d2411b99aa000c5fa8ced009e19cc332866f0cce2b1c59a8201137e42ec11d81eb223a348a08ccc9502d601a467680a9009e348421d80990d721ee43c884bf242e347204ac0710cca06a408d8119205a0254679868d1a91025603881a90236199408c902d040602540c64293a05a09920c6c0710352046c08c818d07c6199481682030dda0992101c17500d234046678d55009e10c405680990d6a1f8436786ff0406000c1a08c048407000c602817500d233948e981a50406084c10b8c29229e43ec098869118990636332902d02ea01a40c682ff012b0a4c13290c9220a19cc337866701290bfe0348175031a199481683e3232219948168265220a10f4186817500d2432402785e9184232d40f186e484cb000c887418d861a19948168003180a34046aa9105086202b41f2818d1852084c896914e823301c4001811917f60d0400182fe823316dc08d81a900e2000c27982650ac6046460083418cce44141a0805a823310f40ba84bf0dda01a400186f5032e066c098815509fe2f8c27a80b10f2e046439d86d68deb199441a91950132066c35c84ff0f721e4427a46c180062fbc81a922684cb0a4c13244f382ea000c6028d01199e357402790b7097e069c8828291196e06840f1819b03a613fc37a87950f2613ca2dbc1a900e205d40348003061a16dc5fd8cc519e63514882804f216e32cc0f186e52192306a2dbc0710352000c33285630b6e1c445f68ccb097e20d486486c08e2316dc149804f0d82432400190350cca25f48e6918e8d8310f4149817500d219cc33786670d82441404ac243012a0842372c21b013e42ea360c003206a30048ca86bb81321ae43dc879109f116de149830d02ea01a40018c051aba441485b83e5219230a21f2ccb7013e086c0c642938006199c5f8910505260d0600b803519260842149c00300b62fc2132c00317e233443a885b6831b333c65b804f03c642ea08dc66d0ce601c419981a902ea01a400186710cca046c5fd8cc519e6352464c804f061e02a40c68d45052601bc27e8529097a1b9c3dc86b904ca0262149cc990ce619c460d81650ac1063664c817500d2199433390b701322ce456886b302261f7c37181930a06350a08dc66d0ce601c419981a9023606341f28293000643245f4429382ea01a400186710cca19b418780a90526333c5f6918d09fa14a425e86e70f721ae404c804d2272125c62a429381520c3c0ba80690ce21994336804f068210f404c86b30fbe1b8c14984fd097a14a2149c17500d202a4027843d01321adc3e7875500060a4c5f2849722622fe21a0c04f01520c3c0ba8069000619c4332866d180a13f429484bd0dca1b9c3e787b90d82))))) (q (q (q (ReplayFast.packedGroup 6 0x174c3404c2b8c621b3a5fccbf9082130a6367869d0bf53096020841f068a0df2611c2710e420a22610c7350dc5306626d8461090d305e230848a982b048c0b34c1386ea122a2dfc5c90fc61bd42df4c118c8a0ad2607c36f181b117c2444c0b86de1232604c6cf0e1e1702602c6250a9e1534023834706f9300e22f848698030dd42a9472d8e5a41dc8d94bff86aa15525fec19506612fee36f86e297f31bd43b54bf7a0de420a5fac36f20d92fce29a802097e31cd43ed90828f1301a40368aad08ba1e245f7c77d08f12fb626e816097d71f5423c860521052fa60c7851097cf112c2e5840e97cb036c245489f8a6a227a5f1c12317c3119c2694bdd85d61a025eccd1106252f5e131821e977f035c0a04b358e1e1b3a584c66b0c02420a57dc7e304e6460c16b4af9a2f21922571c7010f152b7e13982d695b31f543d84ad5a2f2420a561c06900ce062c09f4aad88ba1322542c06d087a1d3253cc0150399295626e84d693d7010404349d785a20c024dfc3f707f60d1482149bba2da1d4a4dac3850223044402c46bf8d7e1aaa17ec30f05f926ce01480a503ea0ecc02c49b1880a00bc03d493d89ca05a2482c4d909c604a400a808691e700d404348e5817a049a293c5d50859148629386770a41237601d903a913f14cc010486d88ce136427d84d090cf02dc0a281268af70c740cd45758aea15ec315486589d21a021a6c34f069a18aa423c75b0705209e03590e4902f43440ea48138f5a0df211ec45f090908ce119823c90130f0c1c947f58a2e066a3b1c7630fe7006c06e47f186461a023f7d08906211fb62738680838f1a9437281c6822f0b440ba81168fd7117c84e47e98a0e113a3f3c33907050b4e13982d28fcb102403b423785121c6439f8310846b08dc11a86808fc314fc31547df86860df23ebc74d0d7a1a8c3ad8059000e0e0a3e7c1d50dee1d6c1c347cba0ce07323e4d0d10d8904663e480f302311f2673b80fb1d951f1681b819a884b0c6415f423d884a022211cc23d0cfa08e23ddc3c320991ee62118088831b00b40d1818d04091ece335874706251eb61a483470c551ea639187168f2f027c016821b0f2d1e9e38886e281d71bcc82780ea8f4702d48f042b98c8a0aca158c2b10c3a0ae23cfd13b07091e7605980ea8e071c0c8ea82fc8f2f019c88b409180ce024203dc06700f51e5602790c48f27013c56a469780a21a5a24ec49d093d1e461a5904c8133013c04c478d80d64352349c0a70d250fb603683ec89f3110c27c478180a2465a3b9c4e920c11dc633390648edb019c91d47658cc643023b1c0430399016602580588b7f197c2df45c18cbe17022dec65f0b7916ee32f85ba898f198426344c38cc2130a08bc069022d074e02781d280f3019c03c420580d6081208ec06902390e1e0288386870b01441c2407580ce01d21f4c06d07d10e0e0288382871701441c5438980a20e220ecc04f03b1075602781d483af013c0eb40eb809a03aa1f3c06d07cd0fae03683ea80ef019c03b476188964012146c63105190a2e318828a851f18c4147447b8c5e11ea23fc62f08fd11f6317847c88f318bc23c42898c620a22103c06b040d192e316864a85a7198c16944c98cc21322262c66109890b5e33182d685ab198c16a464f8c5a193a23bc62f08ed1d7e3eb87a68eab1f5c3af46f98fae1be2364c7d70d911b5e3f386d68ea31f9c3b647078fce1c1a36dc7e70db51d363ef91fe8d171f7c34547498fbe1d8a3a3c7490e8d1cce3a487328e431d24390470d8e921c32370c7490dc11b363a486cc8e771e7c3ce47378f3e1e3239ac79f0f011c463cf87728dbf1e7c36f470f8f8a1eca385c7c50f511c063e287708dff1f143b046158fe2185237ac7f10f591bc63f887a28ddb1e543dd46eb8f721e42373c7b90dcd004e3f080128dd31f843a646e58fc21ba2335c7ef0cd51b8e3f6866a8daf1f9433546cf8fd619aa347c7e90cd518563e5861480271a3c009468b8d16004a362c04f217d1b0e31891a08d8318f432c46b98086417a170c66705c1134e33284d289ab199426a44d78cca135a268c66509a10b9e33382e685c7199c17142df8cce0b7a35bc3df0129000e001917e8d6b000c60246b380063002358c00317fd1ab60018bfc8d23000c5fd468d80062fe22dbc00317ed158e0018bf08ac3000c5f7452580062fb227ac00317d513ce0018be88983000c5f244bd80062f8a1f8c00317c10f960018be687c7000c5fa43cf8006300a1a0c71d05ff1f1438542039b4a3c2c0818f1a82c31744340415f82c219fc0af41a78baa08ea0c6c19f0e01051e054830f04d1046e2ea84288233040477f409982ea0b4485f83010de21f3c39a4095849201c604c8d0900e202646824091813e42fc10b86b080e301c486180990212188c30b82b50122025412682550319025603881090c46185c8618099056a024433681a70ce60cbc08d8665028e19c43378621012a0464215902d093d046e038809902360a4a0cfc7cf0dd6071a04cc1a700e2000c3328667033e04bc00a805b17f62fd403690e1028a04c40a390c3000619945f88be5232a2f845f1804d02f200ac10180750d5a1f8435a86c301322ff421d902d1801080e0018213042e46745f7419f80e2000c0cf81a7040609343368673066601c408d90c300062fc45f28be9061e) (ReplayFast.packedGroup 6 0x187c30b9196a04b18b481251a98d061b028d3d1a3011146961fb83f508c20d1424551a380320fd28d0c5650d2d467e30784c8a33718a482b519980d201ac56f51978aca163441e421f843e204216dc2db066546563308836a32718c433186ce843f087c4205169824645a210fc5c32326087c2e9880c8b7f18c459a421f8cbe18c4036806b0b7e01b4033806b2032087c2f486cf0e02103a8c9c5d1105d464680c821ea31b09ec159518b854207828c4c1af03c1461e3138588a30b17ec636864ea2ff18a415b50c186720e1a0a3c215028d1a5e8608696a2ef06940ec51719fb23f942dc8fa0a2df17344f1516d89c2121a8b5cb750bb22de24acc5910b3e25628b4c46109a5459e31587ad22cb14e40105161817a431a8afc019068a3cc28aac6410b050d661d58409005e02842198339200a1d4c89e86e90ef20d64255844e816701a4059817321c545460cc8d55032d4076138901ca29715940ea514981fa3b726c6c0ff1b19451e2758168833f067c357514388ba11da89dc7990a2144360d0910c82c313ac0b051378dde074a89ac0c919f931866308510a26713340945131839a154a64fcc770e0a327a897c3150a221cec3a2512d9a22193a88dc4e9223544ae2e786d6a253098c18a415982b21a02893c4e9180544962a6911f8c4a122a88dc45f0915446610d80788fe314c42a6432b86561fc234fc69f0c9d445e17681289f8b1c841474deda22e37b41d88fc4a22f0e9c1cc8deaa2271a7c23b510f8c96424c1454795834a1e52886c1e30f29442e22f8c42a2131a8467f5107805e085c03d5103a47a158287fc6b70d2143f6091827b05c1341e68391b2a1f7139c11e50f58c0e0a2a876c7d30e3233fa874c6c9020d4396298854ea1af189430c84a09bcb37946ea50d58b5e14c42a950d3899a13f22c5c719051d161e2c586190b0d43461ce8fc89827117c2738c129b471754041842e87cf0cfc1f34d658fa61c641444d639ac635c46b081351add358e6b18d65026e368a6b1c1390266358a862d0bf1bd943060088005136942fe1d183af1f8942de35190ed070526ee4dd80769a5318fc15e8d28a16b034c23f423784e208da859c7190e7e42c61338314a15f078c0f28de2a13f07a40808e9ca13b365407a8d78a117117c25050899be203e46cb506f81e2365a832d06501ee03f473950659d1a03cc76d40eb81d60762830c19b05e206626f2c1e31bc931361798c4ca0bf1c6414550539b5607ac6d6504f83da07d4792504385d20cca81ec4df0d013ad675a8d7903da3a8281dcccb236540e60f481e51eb10e2e008838aa06b174c2aa50278a62162217ec16f05f91a5e34b81d4a04709ec80fc2eb05c1401619c839907053cc607080dd1e5713a42424f1b8032007c80584889e171d3c3b34f059e6207a47954eff868a0fca777c2ed20453b4e25f811c9d5f05f4180479d82e61e7273ec46906a618aa73bc37b0086154a3c5c70f0f15313e1748c4e8f0b1e1409f4e6f8cce0ba43404da58c6a19226d0c5cf0819366e22f8d5d8c8a18aa6aac68720a5333e3028607199d353e23384d1186a12926a6c6070c95352612b90a09a8b19f433d816502c600f40444d238a62348a6a1c5cf00e635063678701082534fe322849a9a7b1e9c3b04d3b8bb214b42dd4d3985e61754041823e9a6f0d8c1b980209a6b01040464ced8c6233b2699c685209134c6298838f0b1134b60e08d278c62349a694c6850cad349e3479077051134963058478902f205c02c450d89da1432691c5a90a99348631c852d2039347e22485f29a3b31842854d1b9842334a68cc6850d81345e22885289a2b13ac2154d1386aa1542684c28b1a0f1c843ee90829a0b03245f54d0184e2033c1454cff84e20a2a672c1c304e233941444cfd89c2300a67dd0770d8533ce74381351c2d30ce619866a99db1c6c3614ce58e421f7466e4ce38c6e337e3168cde99c31f5466e4cdfa2f233762cf864a97d718b425486e30d1e1cd45f54cd987c216ea66ac0d30516332c669c4ab19a3117423c47bb88be300c31e8c0d094219c43dd8654999f11e4666c28b19971c843c14cc98d9e331e34e85f2998b172410082d70b7a1c3c3974cc38f861b3a660c5310c5532fe59a85bc9947198c36b429b8c6e0a6a350c72119450a6e14d90830d421f7265cc7db201932de139904a996b119c26b47a98c6e09e414587a9053532ce31b827905f2422a657c69f08f12fbe5f7868e9957308423b4ca58cfe0cd2651c7dd0c9506f60dd81bd0c55327e03591bc99330d0c4044c978aca0e2264ac3f507f613745f04c93865209b2647c45d098932361c68020990b10041ff8e22990718b4640d179201931ee131902698f32b642de4c6f8bea31b634e87d88233046463680f302023c142dc8eee98db31b407d8e6f0b7239f2636ceaf0b723b4a635ce2b01f63842634c68318cf18f415f8658822310cc1d181110711319625f83e698c7010c0704c618e761b8a62fc0c3025d31766d085b91b35316e023802098af154c2e885d3011931560d182150409314e17b81ff05bd314683b8740989f0c0c13d82de989b13ac0418168989703f46fb4c458d0a1a02621c4e10909039605b812681bf039400a80de988316b48244c3f890a30f6312854c987311842424c378c5e1b3a61ac34b072530ce3708140985b)) (q (ReplayFast.packedGroup 6 0x1dbc64484e905da199c4fe92d3025a26b41388637247e17441ba921d0aa615340e0858f0c961f4c38c828d0192304a969c6890d0217441fc8351068a12123b7c76f25a6172432f86310d9e19ac387872119120f7c63e83f70cce17441ba921d0aa607049378ab908be19045f2820ea55b07fc95652d39912416c964812d09d20bb433386890d0217441fc83532551083e0da81cc825b13a49348c4f041e0fec00c8351025948fe1fc801f003248fa963c66117894a260e1926ea4af16748c251f98c6e493a692c6612511346e1a283fa983f1b5c39f83148edf4b1c60f8d1b179a495c92589db17661dbc5ea846723f11dbe31883df095227ec47b8b9b01ae112c039840f0ede1c043be8d250d9d495e9678d1b09ba17445e692c7183e199c9698bb317aa49b447b80d709ba18c45a3818b24ae037c0ce8c2ea5ab098c2fb4d1ba58e307c9678bcd0c622ecc47b8bc501ae198468d52d39766499447b52cd8b1e1542963cbe3183e4b1c1fb82ed0cce17442758681259e4b32968c5cd13f14b36966868517a94b3682d863107be1a245d98bc50cc21f8c83e8aad0212459c8fc52c7983e2f3496683df258e4b3e2e689faa58f18c45d98bc5095219843f18ad520fa4b1a966d2cd09d60fda966c2ed0c8e199c34486810ba20fda93bd2a702c5459e3148770a263199c010828122cd34d6627830324ed307e8988c890c620f7c9668bcd13b64b3c1aa836f1a6a114c5cd89fb11ee478c69e8073183d4b3e8988c3989b630e2966c4db08c24b2e1ba848493b7172c2e689daa593117c8fc52c78c0a4b14264810924d14b1631b8abca26343ec1fc801f00320d441a9834520d644c28ecd1d90c02183468450fb86ea43ea961c18b0a154b060648c02a57f061c09e52bd8c621b7437090770cd6183414552a98cce4aa295dc271157d4ae632185390c554ade02b8106a56b093416f52af8c4a186c957437786ee10ba8ecc62d23b14ace3168ad4a563111c28452af83ba163257cc62d15f14ab617b82e29a23062c68852ab81ce420a954c27b1b354a9e0648cfea54b27d40e18984a3b3493c347860723b14a8e927863511e94a8631a8b96a53f09ec18482dea53b02a4886529b8c86459a94cc4db08c24a5e023804309154a563188c22a527199c13d863f0c554a462e486d6a51f070c10e469b8d36192a946c65f17562e0c5d78b610b8e18d4259924ea4e7096c9394beb81ae2faa942c72125093bbe3338eeea5170d5c253928988ba32aa943d077250b181c144528381a64832666cccd08fd0af613d8c4f060618fc15e824d05654a0637887d097e715542a7837917e549fe0c78c60a4fb189c3b8527b8c860ada874d0e90e8149e62338d3e998319146604cab8c5e32aa6b2cd65201949de126918ca4eb1e0c3668106a4af495c335527382fe0c52938c4a9249d49be13882889f8b3f14335526d85d23112935c5c90b8e2652611cc230cd549a6174827b06060b82933c0730dc61c4420852658952035c9065263807e021a930c18b0f65497e92c828ca4bb096c11d525b89524836667920ca4b3184c23e50938cbe293c50785c719013a5e84986489d0b3a1474b81351c61495e37091b124ab04245f052538e3e1c8439a866b0c1611f2928d18b08f9493e3188ad4a3ef171c8fb524d984211fa925c34b07e9492636d873e9acb09c46b252478a624916320862aa4870d441fd524189ce1054242846308c20fea5eec66717b9162e2c59082a47f402c2428487068a48f606c8020a04b4094507523b830e3182096c485090e0d140964be589ce0ddc5f2523985de311291bc44d0a2148ce86a8554a463042456f522f803a0064070522d8952193a670cce10f6148ae22685a10be548a6138828ca44f0db463f522581a60a2a911c17f062548863418680a43f11a401051c3a386420a90ec35307f5486e320849aa40b197c29686350f9a48128cfc663196f18c465b45ffa33e17f42ff85c10f1613228cfc7e3181241f48cf4da58b22369290cc6250c32126a90bc59d0c9148561b68d22a4270d542a65211817a04a2907c4a915a94836841920b8fa6465e38c877b232d48263098478a40f034c23c52058fa6192a901c7d30c9d47fe36b868f0fa641dc87a864a9f63169c2988fb08fe3169c3f851fd984211f28fdc7af0f7e17ca8fcc63d09353ec631d85829f5b41dc1474f2f9f5a3cbc2828fb0a3ef14b4604458b8b161f4a8fac021050647ce235862aa3e3189407680c6a3df03b423580c6a3db33fc8f5cc510629344618a8d110c951936068864ca10b2b7c84286c2a3d317645d751e58a2217bc18a51e3889a2de28f0c36d0aa543b6876900c97b32f6480651dd86f2476e0e58552a3b341dc14551d78c5a18bc52b51d38c220b5a8e3c379085d302632f8c08a377099c61451b7889a17ea8d8c18b0279038e05b80e2a32f11e48c5c61305152bee3318afa986718bc06b8c32a2d345e43274a1f8cc6197c50f5119894e12a4520504f8cbe29ba782c18b18c1209e0ba88268123013c0484ed3a09e3c12088c0a70221368e01691189a7705dc7694c978882325a3f2c0a10fc92416272890489f305f427c4c8989b645a20dbc1b7231531fe2758da298fb171469d4be389be2f8a639c0bd01dd1db604d876c98e301a4332806d18fe416c63e806b18e6093463882511912) (q (ReplayFast.packedGroup 6 0x349454f83571529419e0968b9118f2419a5f8cbf12285419e8338bce97232eac4ea8bb5264e444c8fc8aa893ab27542e785c713c527565bf85c913a9165e0968b91223201fc5d091d71336297c13d86670dc61b5c39b87d31496165c5304a4b85da4a340848770948b19ec9164597948a28e41ab8597195644c452e499ba4d6292c4cd528d955a293c93fc3e114dd2ea61ab8d24974304b452c4b9180fe2e840968bb5178627e43188b9124d204245d486e30e6a1cdc5e58b8916ce483e1ab90b4972304b45da89f90c6209ec1768b91241e1dc2916c08902cd483e5e186e30e6e04245e58b89166e49fc5b34bcb955a2e741f08bd4972327e45e18b9116de2f2c1ab92e0a4070c0c97251c788ba40526d0c017003e0df25dcc6610cbe2ee26a6c4910c552e8603f812d1742170c6d08d4ca263116c6604da1a22618c433587212262163c83384a915aa1814303863519560a241aa81c10aa214c4950835716e935363188d4d0b3a2d825d0c07f17420d546d091130c62276c83384a915aa18146555131a226276c8984da1825a2e841aa91130c6201fc5c189db17462d845d589e717661b8c22383e11b41353688989db16c22eac36b84b324052e8603f8ba1222618c44ed866b238e1c842c7855503820a246a68607241d471e88991318dae419c3e9922ca227197c963506796e22ef461284ad1a493cbe5848721051218343038ad49a9b26142d18b7098f331e42e385c913b131e65c785cf13e12e86318812d063e276c33586d70e421f4c5d08531251a2eca612cb9306ae2dc25d0c5530a9a07042c78d4d05112d7e176927d0ba215342a7836720ce4bf2190cc790c950c7e330865f17410c6e2a685550a6a073203fc2ed222649f427585d106360db42a987cb00fe010c0b3431ba632444c176927d09d61744644812d0636119c26b845907de0c7c3e593150aa60c846128164863f13ac2e8807f238d0c6e2e884eb2632444c176927d191204b498d87cb0aa6153c1aa83670b1e16bc98a86410642058c064831f08b60c6c9688bc316be18bc8fe4b5f96be295a18dc5d105da444c93e931b0f96154c1b3854f0b5e190418f845b0b1e0d5499185d105da444c93e931b0f96154c2758c8926320d9c98a832102ca108c18d431f8cce4b5c898431b99124c6c98a831f06420c6c09684fd175625d44f382611e5d444e2e8931902464c6c98e91130a9e0bb418291caa64b167c2c8897ea63713ac2e8801900fe0de49645113a6364c74992836706da0d542c7811f025a16bc320913108b6444c88c8a5908ee1cd43ed864f14e1444e09183670c82047c898845b06da0d54096911325a22f0c5af8cab175312ac2578b6e96bf18c44b98ba916be279422682611851444e1b38641023e44c41b6812d22264c86990928ea64f12cc5b0528f896e2eaa889c45b06aa444c176862905be07fc32787d30e0e4b3c4ba89e704c24a3a8b7c5c522dd4c962e882ed0aa6472e8e581cd05020b7a55acab5094e2a4a991d113264312a42568b70a227444c327447b8d3e11ea98fc2710c6e0a6298ec5350a664bf298dc30526331a246445317a1b640ca987d30f16554c5617682e105024bf2989c63514d54c4612e8310a23344645208a67094e295a88cd311223212cc51b5311947612b4528530f89662c4a986caa1095a2a3a985c6131a114bbe97c82dea04b18dc31a8ab8825b4b4c977812d25a60dec1b4837514e2117c812864525c64bf2984c44b089a28d2983c62d0dad49fe225927ea60b14b42ec85bc94bf198432f8a5ea04b29a431689db209e45e48125303889617ca849c62d21254c062ce859f122945a631691689497173c52552ffa5f20b826d0c7111b414bf617692f925f7008408f8770a5c34b845dd52f985020a0c01052f78a6a06fa97ac2ed234e066c0b2504b8c62412a979c65f18f54bc60cd81629787198432f8bc296131f7458452e98c1a181c92752c987f610b2839c65f15562a643d3c7e320fa4052096c4e9025a118409184d7090a0dd4307c34507e904b6096907313b64bcc318860f25d24b4c5e38bd506aa0dbc33087a725e1183e09692c920e6276c2768631172627d45de8bcd07c2198481092d30d9e19ac307861306aa1c043908c090822086414452f389d208f4977c37b06d2117c274863d090e036401092e38cce0a0429a862aa5c318c45c889f325c22dba839d0730fd61162964d2c9259f171496752c9a5c64ba496992ef25922f1a977c6310cc20dbc1ba83550d9e1c0497792c925e32e744fe8b7b07c2111c6d052efa5922f52974d2e925a60dbc25b865f0c621a3c3ea92ef25da2da2977c6310cbe1a3c3ea836f096e0dd41aa92ef07c234f2977cb5525db167432752eb8c0a1322974c631258e1a3c3ea92d306de12dc5bc859717a248fc9629082a4ff12d493f518ba3161312968c5c525a127e64fc85c70b9227724fcc9f90b9e2e6232dc5a70cb5276e2e289daa5cf17344d452e58c8a4632971c631179a27d45de865f0b924b4c1aa837506de2e4c5b892e18d9e0f8438084491b414b7e1378288a5bb070c14452c986f60dbc1b484e90cce117c9648c0301b24b6c31e8021050218aa96dc53107254b6693e854ca5af0a0c31552d389d208f291fc531255104b627e812ca42b174490a4c898ba23bba3b7cb3518f904b6644905b2592) (ReplayFast.packedGroup 6 0xbb429885d12636153c18491ca8a0704b488986310a062ee44ed86d70f7e2ecc5a389fb17362f445e28abd04c6112c31c845d0bf617dc2ac901c8a0704b4889863105da2ee44ed8d450dae1b8c084873f0e6e2ecc5a389fb178a098c2818cb89773174498d8bb906da49de98e854c97734b3c88986d70f7e2de45e885931771493e5d98b9b16f24a2c5e2522b87ea0064070922ca3ef2e0c5d18baf23c70f8463e4b27964e471c59c4cf980fe16b467c85a70b1e0af42e2865f0c621b5c3df91e313a624348fb89f6a3c7197c31886d70f7e478c4a98b1f168647de2ec922aa3c7098c80485f5089a45aa8cdc9e70cbe1b5c3df8baf16621764839c2630be933e603f826d0b5a163c15e863119f2276c229907323c62d1c4fd826319e933e603f826d0b5a0af4318812d1912194c5d98cf9233617344e089cf1212129c1338fae99f32d1c4fd8b7904c6129c67c519b8b5a163c839c6d70f7e2ee64fd91e320122d1a502c3730aa11ef66318550857b18c403f8a050d0a0af46448c79179a2adc32f866b0e4209c495282888de3159c37887bc940b0bb4502927d0c6201fc5dc8c79167e2e4c5e689f50cbe1b5c335873f0f7e1c8413190732262351455b513184e249bc18a828b038205fc064854f0cf6058a839c58f0b5a40242248b7097732814318807f179a197c2e286d70f7e2cfc4fa8b5f04c6163c2d385f5174f17645e44b5f8ba20bb496c837916bd281603f812d02462ee45028685057a322463c8ba7175604248398c81155541ce31886e30e6e1a1422e901520e609c46908b8d210f18f4682c5a70ca92e9e5dc8ba7156632061388a6781a6412a502c12317720424318812d140a31e43718737179a299c5d54bdb8cea4122584cb090cea1952584c5a70a621fc42a78c051a6e0e3c0d7858894cf2e4c8e38bbc940b048c5dc863100fe28145e685c50dae19ac37187bf0e1a1cdc091931b09d617440848b3f13ea2ef4131931d155a0f7c53385d90b722f2480185a717b5299e2e685d10bee17d4222858f0856153c03781c10441103e2f08fbc80ff039c03f8a7085030984490407f850204b41768597024601fc07391d709be2f8c276904f13b62964640904f14b212a468e428194d2039e03f859717c613b40738bcf20ce18c44ed82ed0246137c3718711173a112c843817f02ca119c03784d707be103a073c59701ce2f8c276807f05020bb409192690c62276c26f812d14ce12a4584865f1a3a32060bf8d0502c52c26254812324d24b1455e827101a63422533c63117062ecc32f868f20ee112c8438aa902fe49da140c2ed0b2e048c03f89db01ce49a4502863124fa2f3432f86d70d1e1f4c83b8ab704e218dc8fc8a670c960a2425682810506163c0e08b711a6e1542073c63101ce2c2464050938dae1e6409184df05da3184284817f09da05948d384d4961301fc2cb8be320ce0bb433384df0d121a0409184ed13f22e742258b09210d419e32f8bd4a0430bb40918d4584f61dc2669c4670c5532065e780e785da165c091927d09be01fc096866717c613b434486811902276c66982f701ce276c31889e717664bcc5984cd385da137c09182e10c524bd426b4c81824618c463c8b3f179a27d432f82630dae1cfc18a8b0982fe3512073c4a90c624ba49068b0901921c84916816702c601040bf80e72261292e32f86d68b2f165c5318597149629c25e5c5311901292e03f8597025a29a45378a590952292c13d9092949704b403f859723ae266c52c8a5f0dc61cdc5254b9181a6334a3a5c77125b20a041418d368b2f01fc2cb874b17222f1a5e1c25522a92ea6138904a97232f0c5c88bd508ba18c44fc86e30e6e0bb45e5810917522e7481092bb09da419c55f4ba9978627e437187371796042413d905703fe2e7422e83e1204247dc2768ba88a07140c64750679a422ea65d48bd2972304b45da474b80fe1d2c5de8b910952276c318911320ce181456a506793b612a431891130d1e1f5483b8cab06aa419c3038635178214c48985067a226493a5c8c12d1745298625892828e9701fc5c88a608d171a2c3a54b91a0ce2e42898c64f22620a2288cc5310aa1419e4ed84a91973117433086310dc61cd49034a45948a154a640c38f22a92ea693e85a9071e19042c4849b049a466a5c8cc791722198425891f9156d2e4613d86610c6231e43718737179a11745c990150212299e17687708a07140c18a4a61825a2754330863114c2279c55482710d1e41dc14481c312e929865308a05025a27541768bb3096e18c433086e30e6e0f84533810920ce4052533c27b0c62415c0ff924f0c063022530c12d1705282e0c78314940b04b45d5459780fe2e444cd812d2232165c5338a05149a290452b8a6114da11741f092c6940b2e4403f812d0b2e299c4cd911914be475c5d48a0b19022812505c99b14be475c96b8a0b190227fa505c45d06ae4b1c8a183e10e6a32e4505527f88ba49fc96352d7933632045004ba9972201fc09685971336446452f91d722f240345014a67a232291c51d8a0714ce29445d48a5a9723165c03f8b90a4d749ac23b52cd894e4b1e1ab844708ee1034935c7010efd44c60e092cca0cf18149274bf18cbe47e25d4c3570c6e2fc25c8c12d1722419c89889f9178e2e745bd84a7175144c64ed84a9222647e455784a923f2)))) (q (q (ReplayFast.packedGroup 6 0x1b544eb5323a64627f29a2cb0f05f22afa9a1c4df08de04849a0c3f509ad2a4e5458a8f09522a4a4aec95d1306111c4b34df79bee3b0299fc6431f1618aa49cc939122540e60e190849f6f3edc6df90391e9907de0e181f6a67b12cc569533383861b0a536c2a309412886510820114d94c8e5ea8201161d4c7632291f29393272c25489c895ab18b48128ad49f1709f47c547b980821ee27cfc9d113e6129c4f249af9e2e4c8c7cf89af1f81481631692049f6f4ccc98e4f8b84fe00826fccfb71bf207a47c5533b85920a4a99cc18f266f111c28853358242135a999c1ef03c63722998cdf31f6607a47c3532f9a6e4cb6322846b04fe18aa995c4e92016008406c84869dfb4c8477e532981063452993cd3f15f7191431482b2956b18c457d4aa7956a2a9a987d30f163a2cbc2538b3ca61f4c3c25684a9162d3bf65bd8bb5094e2f3a6fbcdf71df94c8e7e08faf061e3cca6fbc0f31bed4c767b890391bbd4c6602280e0a62b139491049398d8624e2989c0b9017618aa96cd2d91ee207b46ef52fd89d6149a53dc27304e229ea97ac62b017e128296ac44725a94bce23784d2a5d3172c61452e1a626192a96cc1eb03ea372296bc5cb19bd4b561ab84a71fd5330e1338cc2a59b12bc5b452c788321a0295dc6410b094ad607784a0a54b048c26b528d871e0f62945c6430b0949fe32f8bb28caf0afc32b4be389f62f8a84cc63b0d06426293ec4e9090d1e2e3c59014a4ef09c493b4c5398a60c4239cc0b10e7149de8e584868f4f197c3d3525f8c8218ac8b2c53722c9493e1b2848a8e0f1c1c39f522b8c4e4552912c7490d55483e0d28c9ea4134a1c34751f785fe07fc10e47c78f8e1c5a8f1c27b256a46328e5c0c92095466e1389224a26304240b145ab8b564122849c2830ee142363178d1ca03b112c6304d458956034c347904b0efa4822699c263141534ae0798ef094cf09c432f8a669a43063c60f49ed8cc2197c4f64ce199c20c4a689c18f225d003e00785fa972f098c8048b97062133e68468ce198a20a2a65cc7190d8d311629686390bb22f6e0e8856697431e2c2dd4b5f89fa127a206c449081917de0b18165030700f4070412d84e23352073c54d008e073203fc07f01ce2e8203fc0e714d2060c09180e700fe04b4644868516be169c2d685f6825b060c096807f05da048c93e84df0cce18f4233862b09ae0a0c9154b978d3a1d0a593c4af14752c2631a8ce118f91d2e13389bc8307060c0738a628b2f16b4699418383061d2c1b6931b0ba2165c2d692768e97165c073812d14b2060c2d689db2226039c176862f0fc641f49469049021219d43a541838306165a542c2610be928fe1aa90d493bf11a431542bd8b3e09848c2418381ce04b40c186851912296453489db14c6290c15e8a4e8307060c2d380e7025a277c53449f784c6330a4efca590bef09b42f08a6f133e290c5198a6b094e098c2ec8fbc8307039c53480e7025a29640c185f706aa039c53189df094e4b3c69249df81ce290a3e3d07d0989060e0c180e7149d060e073812d14d2298c52c83fd13360af40c18a3e857b129c93f418387c211749668a4281cf039c0c182bd1a651566330865f170d0af603f81830d0a322415e8631025a0bb4333858f0b5a169c229855909be31142a289df13b627dc32f86d70f7e112c3e391e90be527de4ed844b13ee34ac5bc8357176527de3e38c2912e209844f149df8c62276c5cd865f17061f1c2268b548f8f1b5c3df90930be6129c8b547bd8e761f1a2acc12d0d0a32242d685a70b1e276c31891130dae1efc2ac87bd089617ec2f985d9107f262413089f68f7b18c4889868f0efa1b5c3df8bb3089617cc8b584a7241d15665cd8b55089a17cc2ec8b968a0748b418dc04102cd060e09682ed19f2060c26f812324fa2d7c3b886290506135c1fa8019068a1ef49164183a22633e415e863100fe04b40c1831b0ab22c244ed866b0e42140c55789ef24de16960e1897c8a0714c4318911313b619ac39085030b4a0f8469e835517b6348a2d2ca9f24de07045ed854e8a0718c433587210a060f8469e83550aa207049378a9506ae2aa2281c6310cd61c8454f8b8316aa49bc22e84a70382344c655431b8306444c67c82bd0c6204b418d89db0dae1f8c3df86f50a0647dc2d2863113b61b8c39b866b0e421b5c39f82ed08ba20fc5cb89f716862ae48e38263021249f4898483f8c621f8c37a89df04e220fa4efc7e30dea348441fd1e3153d1eae69b854c8a07444c4ed812d0fc61bd437187370dae1efc2f082ed1a8a042428185a597162f044f78b390896176496a4503a3ee2c9c8e38b9713be1764131826d09563ef218dd31b0ba2060c67c82bd0b8a140c1b6831a8a0717dc1aa931b0ba2444c318812d0b4a2e8c98e85028b4b16942558d248bef4c6c2e892768b4b2ebc5b085932335140e318868f0efa19ac390854f0a9a07041aa80d324bd060e8898cf9057a18c403f8647025a0bb428185570a62156458489db0dae19ac371873f0f7e1c8439b8cb9072a2ecc5a389fb107e2e6c5e28abd04c6112c93785fb0bee44c418a81c30b4a04240c881830f562a145564cb993b6444c9274b0980fe18ec29882ed0ba24c6c2a7854d06ce4bf48e581af04ae16122acc07f0c7614c409682ed252615646a2811f16112ee615282de8ab3) (q (ReplayFast.packedGroup 6 0x7cc0f38dc69b7307ac6dc525981ae496482547a78b8e1e9aa1ac18b2129491622f9244a8670f042a6543188ae0f72a17c5c5285b035c825542b88ba034423c5429819e4762a13c36f187a310a605c4e11815461e1398cd4974318b460f44c387c2171c5d084c2a14b117c8524f0783da07d47504e878432085c74e4c7b8b9a31ea73fc073082533ce6798e7e9c93392478381371d0d3d2e0f681f503e63d2a725c6630316307a6b5d13d276135a609b8e4a9acf35a48c38d67042a35aa8c3c217043236f26ecc61d230d317662e8d929b7744f41c24d699ad236ec10d8dd897e717445f95425803e007414254238ba2153288fc4e706ea447c60054218cbe171c36b541f803a11b40938a54a5df0baca0f820d25dd507e010812525fd0b6e17582db047d476e2e9837b23b550760438240a83714d40e48c00a4830dd463f924125f909de32f85c52565032e13b80cb0515506609889baa82f18dc350926ea82b048c9345413883611529ffc1950a45437e21189ea937702849d8840113752e9625b8ba49f87237c069888297b7190c15d46398c722f6a77ccf871df20a547e143218a5a17642c8832083ef437c0fb536f889230a2432c2f310c90b9610682e4a5974ffc6014f778cc21a3a7afc5d30a9d3d4e27392ca9bcb4dbc0104dc39ea637946e14f539ea607a40f28f5e9ea73d4c0f78f7684eb09d414554118ce619bc11d9102a81f19ec33e8164a81b199426d8680a817136427281288e0713a43814f0b86760fa4785835a806b00d4044540993ae0d14038540788be300ca02c4852807011482c540199fa13849ffc04509094ff631b8cdca7f717442aa53f9816e02ec26953f789d2122a9fac139026638ea8d0c441234134be014833b080a34bc9f9c09b00b10a6631c81d105314fc69f88f651f66078c7c353f1a7e207c40f38f70a7e33d640f58f4c8bff197c2ff53ef8c5e1b5a09ac1351c313a0600c805e826b3a0409a8e88a7db388c70c8e250882068419c839927154fae1cc8339034a11049c55391a72217ea0cfc02d0436067c6d150898ba63552778d3eb211136566ca810301ee3bc26cad3ef1b293b969f681031dc94fbe07c8de2a7db370407c8d8ea7d7040c07b8ef6a7d3006c10853e785e205929f2c56b0c553b5e98980dc9b4f43841f24d8b81ba02d46d3810301f2362a6d3cda701ee3b5a9f1c4e10a514f8613c82d4a75f091462782c4a6cf4ebc9b38d78a7bf011c1b480209ccb10dc2208e64a7bb00e40e685d30a994f6e1e98458a7b31a0c29451b98a6246e29ebc03701c14f569ea8b3f030e22ea9eac18f030a23c23f4c39f0fd14f4e9e384d70c1e15429e8c443086e142214ec04d009e0a729e7c2e909ae0d1418292fea79b41e484a53cb8d0641229e4c537072216229e3c62509ae0d4c1fa53c58c52187424f49e593ca12ac4f953c3896e12c44f04703a0161212166c46b094106ae16681ab0e0631da8fdd1fb0b754f060239346a77f106c22b53bd8d06195283fd07f09894eee2b2855d1fa54ee62e285cb12c905660ad8158a76f17541365235809648d284dd09b03c14ed621f9004a76710cc80253b188720cfc1c15133817a44ca9d7c0fd01ee39c29ced39d0e7d3b9607b8ee4a75b3e0c14a8fc0a757029402c53a986de174c69153a78e9e0d6a69ec5cb1a794e9683c813ca7470be49cb53a1815a0c529cfc2ed05c14e763959396a737035c67f5399a54e12229cbc27305a94e5625b937ea7270dbc61c52ab89524aaa9c8cc6d0c954e3e07980f11b6d32be6578648853309e417c8298a71b174c88f8552a6cb0dbc69152fd81064bf2952c4df254947762ea91dc980317446004da3813e368a9abc4d926ad4bce26f92f2a38b174c9b2515f86a2457a84fc62d23890d760f2909e806300c41d2833908ea0d729c5c5650f3e452a9c4c039211d47ae8f591b2a49b18bc9265387a0d24c629c2c0d723654e0e022837ca70341e48d9537f819e3422840c45d01a211e48409094a6fb17142e58b98a6f73aec6f880f31ded4de61358242a6ef313c181822306654dd607690d6a6e703b4549537181da0ada9b7cf8b26394db63148c10a6d714cc1b4854ca6d315542a7853306f94d9e07e80f11b2915f62be862a927b0bc40ca893c954f190c2c447398e722a9a232c46108ca04ba9b2c5350392153a9b1c16902ca02dc631536184fe04ba9afd34300414d169a28b48a6bb008408f92fe93bf19144ef535b840208729acc4fb26ae0524291535789f62f829aacf651cc208647d0506f922a12cc48e5065a0ca36bc8378d7a8127158c04983f0a6a70dd42175351842a0c429a6c6630cbe2c328f9c6610cc62bfa7cec36908c6122a7abc64123e5395e33c81689cab19949a64e519ca23e7472b82191eb93946728821504363952728ce51042e3d5a881c56300e2440c27a534f85f2283a9a6cf8b1ab94bce09092f29abb119c6ae534b99161a029a4c0470a99024e1278093042e15823f2c02f0fc9039e31381b301cd29e600d8a789917322c0b25347868a008299ed33d15ae12b4576533d89524cf28a4c3f90a660d142a94d9d9b3a3a4c6c280f71cf1367698691491b394c3607880f31b692886510899ca207093c88151d78b720812549c3930941275e87580708e734c342598a928dab18c48eb411785a21ce2058c0b1022e) (ReplayFast.packedGroup 6 0x38841228e1b05a202fc173801d07260f1c717855d16150f5605e8e13071638741248e21048a386c16882471c32069404780af003a456c87b8207023a16e4649438b818202fc00d8c07071638641ea8e250b0203b40f043d58716386481f91231ac2006c05f80c107aa387c05e8e13017e030400d82ab0afa07821eacc0703ea38bc70f82ab03c215c49f2438ba87a40fc04780bd1c2601a400e90411c5a110c1c58d61237a389488685570aba0f541c9510da37a389481f910d1c2e179c1ea81a8a37b40fc2b2910d1c2e17a4a208e288717023c02780bd1c2601a48a2913d237a432c9f58e250aca0e2c8a553eb811e02f47098069018202fc00e8c0722a60e548268e2f077638aa8a9d153246a51342ab80291c5e450664c8e22a083205c81f8015228235842f385e91c5e41047145141811e013c05e8e1300d2451424b8e2518b650ea047c0bd1c26023c0bb816b02ea38b470a8e2104ae002c12482531c62358470e8e1903d2125c7128c5b2341418e08e8439192712ec1fd8e26902f02fc05e8443088238b48318e248b0315e42c0862a8afb301c2be8e310882155c03486410c5615ac71783a91fd645022bec5770af910967158c6b0206387c70a82a7084905ee0bd817702fa384470988171c4114060258501086a40ac3a687750d26324c1fe905d09761772957c27d255e4ae2658c43722891e7e710817d1c5a38840bc8e1102ea384c05e816f1c2a1e7c1948cb10546066c0a482df275713ec097515d82063852282c1e9275513de28281711c4a10cc27b8e2a9b77388c7128339086601441ca902b049638c48ae8e15048e09141248e191c3638842b2816f1b761b928aec44500160f5a649d02b088a389c7648431089d02960818e15014a38643e2943d1c39029619c84410732155c1c2913d00a2091c70e80a518d60aac126879f0dca386a3e2c00b1ac2301c70c915d03ca387c70b8c93065208be117822b0f89457670c85571c3e324c12282131c3645749f585b91c46519e9e18e26a8cb079ca31c1a91c2d518607c8e149d033a047085005a00a385a815c0a7015640aaa2cc0291c451f9e1cb87e6a89b07b400050c1882a115281fc0a9014a40ae70a800b1ac123fe70d8e171c3a08e410a88fe89ef4ed427b86eb0ead40162a48e229d0303e471547cf88620cec1f443d5879638ba006c3c91d0240aa005c00d07aa002c71843d584aa00321d2c5e51c51002e0058e2f048e0a5e2f38e1c81d71bdc3ad90c0801b38640058e2f001a38c4882806300b6385c01d81e71c5617949f680ad879238a2006ce19001638bc1258e1d001a389403183c9009b17c4714400d801638bc0f58e2b07aa38a48548e2306720e942af91051c2e06843e7400b990a3894a268e31001638ac006843f086638b471483d3207d003646e8e2328b23864a268e31200a02b43ac8e1121960a5c14891051c2e06840e981e30017092c70e400982f2013414a8009228a4444890800d03b10026004800b01d5517e11c821503de2402a2ec16d02de38441578e20a767068c0f281d49ad703bc7084c858796018a62dc3a71c551fa670982cb024d1b9603591448da31eb462d41c582f2387c1558e10816702cc46e8c85015610c471587e91ad61de2059c3971c4600ec36840ada8b2386402888dd1c56388c19c910500b6018c70b802307a606840f18e29086602b49d980b30ea61d648ad86e52196074c14a8e21038a516e1278e1aa8b35134a2ac2551c6151362eb944d1c225164a2a8e1ca8b3237471184411c5640143ac90cb220a385c1238e190aca06840ec9457852a0924710545580c60f4ca29c5e91c515136a2694519c52513e1e98062a89b38c446e837f1cca38748828e2b2892385aa25c3291c3d512612382451c324fb43c08e1aa88f029c02c43d58b1e0dfc222944507aa018aa22c03b00b5510e19f833b1c4a388c1e280648f2b01ac3ca5441a23a50fe2f38e2ea87b07ac0f181e91c5e385c6b085e9223a38a2a1dc565088244f489083850022452aa1cc0ad03d20e8c8d053c3882a183a7a5c4cd20b500062ae80011e954cc670884971c59205e8b08e1e800300040058816a28f05fc0b6816b1c22384c05e84cd226604bc17691469fd71e7c70f4389a27a0e22732c5e91c611e7e6398e1302d605d470a84251c411e063c08e2f03ce441470b478180c60e5446e8e2307960f4c7128e650aca0ce43cf878105220a5a771c5e7049238720e2c1a3042a071463b872d272d3b6e2d485d321a931469888c5125b937fe76d8dff07463faa76dc397073a381a735cf331b5e03ec76d4e3796622cfc2548b489b2703ec08081031cd535de6bb80f51b2538ce7198219042a38da719ce33042e3b8a96cc4a9145a12a406b88b493cb4f0c4f249979f163042435c645093d21864cb886b01a621824cbc0cf01a2265a829c0df00913b166428ec49d93414c76484051c51414e20483ff1c4d26be72889ae9e9707b48a94dbf9b7e3d947c381e51be536fe7a581ed03ce36fa7a5cf4d03e6372243fc8db01a621fa783d2d926613b4e76990531b6d3ad60698ea781a222126e3c1e703da37124a6c94d031e061c427494d929a061442b4dbd9d6a36f46c381e91d4d370e06181269b7b3c1c0f58d749b73370c6e38f4b1b72370c6e38f4b1b7950de5548af505f22cc26e3cdc303e2))) (q (ReplayFast.packedGroup 6 0x3584025838503aa44f4124822f1c42385412280a3102d0bf61e690c0845f064c0058d61180e0794136822f1c2d0b66712809903261a54718844101d60cfc14b83850ea6456c13682450426386c0d291d683ab11049c581a503a90a5e0058c5b1ac107561228e1a838f0a447f58e10834309243cf41939c4a38a4219800b1ac20e8c81580eb0096091470d8e1f04921e7c1c486e482f7301c1958e1e82e30e8ca2340eb848e38642ab80991c5e051c1258e310aca38940758c3502e238a4618903104da15c42934171848a0264717824b1c62091c70c85651c4a155c0758c351c4e002c6b08e1b228216e4222843d00520ebc7648f0a81d7026471783c71c5209140b88e1b1c5a01ac07541718016324c6b04147801635847158103087d03ae1e18e231c560e540058d6102f61402059c1e50342009c0e39446815b17644c64099801a02642ae804c8133002c6b08099001a092c718800b1ac2091470d83d50492455c71086f323aa1bac0598e25088202b2059c00b07163582056c3a90d2d02660f6800d848e3862005c00b1c4a02cc717800d1c32157c04c8e31015a38742f881eb1c5242a471182510736386c0759156815b0264026c24b1c61003604c945480170264718824b1c3a02cc717800b1c2a095412882571c32386c71081eb034a00342ab81d522421c4c0a38e170be202b40d4400d813238c41258e1d016638bc006804c813302cc71780990aae156c712800d074902660598e2f013205c471490a91c56064c70c82971c2e079c9f6429782e238a404c8e25088202cc71790a91c460e6c19c83850eb2432c0c98e19052e510470e82451c36455c3c094571c210a5e0598e2f03ae45dc0f58e1b03b3091470e419383b220f404c8e25088202cc71781711c5242a4711839b06720e143ad80510016385414b945d0d7a40fc0c94297849a386c0598e2f048e462470e82391c2e07c410a890683b3026405985d700aa161c0ec8039035e008429b915483b302cc0b88e29215244620b8c0b3192902660598e2f00aa02640b88e1d03d607c470c8e17007206bc0108343069e4f720b8c099016638bc0058e15048a091c70d82491c3201ac0d287811c42013ca328e1102de0f2414a8e2903b240ac8908cb08133026470c81710327091c70e4171816650fa04cc0b31c5e0a5c04c8e2d001638540b88443048a386c8ab87950de640ac3758e290792479c22c4099816638bc0058e15013205bc7718e20813302cc7178297048a386c12491571c421bcc8ea86eb01320a541c08e108133455c37991d50dde178c02a80990602384c165812f09761334713843d28860fb2059c00b1c2a3a04a28800b1c2a0154603819302e205bc0b58e2d1c42384c24b84991c4a02cc7139147099a0fcc09782d91cf9064e0c98e1d11ba092c17e8e311c5a125c7158dbb2892518a17ecc8511ba388c00584f71c29064e0c98c851c49064e0c988dd1c45064e19c839700163854219902b1c56141c70f80510016385402a80ef218e0a447108383061e1d5c89e86e723aa45140c982fd00d204c43f44c958bca38ba002c0550d4e44840028c6b052203ba649c49718d52c2e715903f074e2c2c70c943d23412c2e8c482ab18d523fe1d383b122823892369c027207e016435186fd0da5205e70d816f0dc91b4e62a91a11c36093470c46959c5638bc1258e1d289e35848ae800b1ac21a540f488168d2b38ac81f82510da6386c3518695102f095470c46d38016358436980590052009c80247c58a92385a369c3b1074e388c712856d19311a5602a90f90d8a0a440778e11052a15f612b8e208ae311542718458887f512c70a43d59ac240fc70e824b048e09147188e191c3615740f691570dee1d6c1ea8e250752325a1eacd61207e38741238e1903da092c718855d048a386c8ab86f30dd647541248e21071731ac1c0c05501de125c1488e2d1d5e13e404c82cb097604760978e128187030c0628580811f516c710405580aa3844715808f00165182002c1e90a0a00140e9408f9ac231ac02ac0af003a02f47098069011e0154718824b04ae094412a8e1d1c42386c70c903f05a2013c08e8e25092e38b464a8e271a7610ec873411d80aa38c412a8e190716094470d81a5002a092c70e83d503aa157c717804f017a384c12b8e2105a240fc05f82e7011e01a406080af180e23fc1c0811d0da61a5421f8e2d09321f821c0c01500aa38c412a8e19049638741ea82511c360e2c0d281d500b63584027903f011e02f47098069097615c435291c9087210cc1c08e271c52141481494588ae312ec02a8e310496095c05f80bd04a20b9c7098e211c360b4400a8e1d04aa38641ea88ff071606940ea855f1c5e016c6b0801d22b61ba410383fb0a92389c711833f07c20e74014835a87ab07a402d8d608717015471882551c32013c05e8e1304ae38841288e1b05a2092c70e903f011e01a4057801d0dde448487b90632289015604780bd1c2601a406080bf180e0e2c70e8245048e386c70c83d50dde01542ab91570f0235840f68e2f0ae215bc71245719c32013c22091c92056028c7148e150f8a38aa02ac3d50dde0e2c70e82471c32013c05e8e13048a386c0d2808f00d2205c8e485711c4a452c3c080551ac115c61c58e1d048e3864027808f017a384c03483d5102e47248158e290492) (q (ReplayFast.packedGroup 6 0x375c0f98f54871349a46278303017a093415d4387a6ea227a1c2c5310b5228121c1c185019e47aa17ec2f302c50bee17d82fd17790e06234839109410cfe29b83910b050bf65318635178214c4319833f0b060e3c17e433f8c6a2f042d482fd96d212e417e430f88be2e8a17dc2fb17790c0615081dd04a6502498e86d085f7298c31a8bc10c6e2abc2eb897d0b3e0bf42588ba308be310c29890fb06de0bec5c58b690e3a11242e58cc685fb25f42cf8635178218dc557864f0fa61c6429882fb1746034c87a42fb99fa4aa406491b315fd0b66067904a859710bc68d842a852f18048b44269849a2f6a117d11705bd081e0688bee83b3007400c80dc83ab0344069887c838f12c45d241c58cea19f419741a184f64d820bdd37b02f639cc0808d9682f703ec07a8d7a828f1a1c1788bfc823b37fc1d78e02822b3bc473540eb84e24dfa074c0d7207611fa052c5cf24cd028e1a0828881331714982408f8ba6154a02cc6190c362fd202ac1ef077d013633b8675010a10b2014c5d52651008e31386190565003621a817d0e99002e20f8efe80130bc419940078cee395a002c1af0da100060008e21001610946b040018002001c04c8e248003001470d80011c5200341288e64800b00047148023000e3894006804d1c32002c6b081e9207e012c0358795228a155c35380091c460d0c1c9800b1ac200340268e19072a0012004c029075e511a000c023000e3894006804d1c32002c6b081e9207e012c000869504a2386c0358009228a1e543538557136640c471140098002001c7128257014500060038e2500163584006804d1c3207a404780a3049e386c00087672242016436240018012001c71280550aae0e4c19b80011c4e38c404780a3049e386c2dc802316ca0fa202ac0011c4e38c40038e250012023c051824f1c3616e40268e19034a008c006800b1ac207a402a91570dde456c2f18207059611541fe83eb0976045408e408f8002389c0368023001a013470c800b1ac207a481f80a50f2a03a404740a5801a013470c903f0002389c036800b1ac2008c71880071c4a07a48a980a51c5e155c47f8e2a81d3008c006804d1c32002c6b081e9207e01543c98291028d029671885e70019028e710809982f205f499840099c62001c712800d078e50fa000ce310046001c712800d009a38640058d6103d240fc04c8e21001230d41ca83c71c5e31ac000849702fa38b2004c0071c4a155c1c7804d000e38940068e31013238840118e19001635840f4903f0012384424b8e2b1c5a05f40518e2f07760002051c0991c42001c7128023001a40fc0268e1900123844249834b180e413402a80ef0546387a04cc0071c4a002c6b0800d009a38640f4824f1dc6386c71783c7186a155c17e91571c4643e401486a30a0a0ec471540238016358463580071c4a002c6b0800d009a38640f48055180e03bc1488493092e38ac7168435088610ec7148e311c4e1a541a583bb04a2386c36290f90d4614144d980231c463e2c94d903080b30a4402a80e91ad5001e0058d6118b60164714800d009a38640058d6103d240fc8d08e310d2a09442af8e1b22ae1bdc87c875b0d460e1c003850480b300340268e1900163584a1c8e3100b2094470d4059809a38640058d61001a50e4718857d009a38640d2806b0866002c6b083a3001a07a481f804b0fae10cc0058d61074600340268e1903d201640e986f721f21a8c2828007108d01660bc81c6809b003412a8e3128a6094c710824d1c360954718800d207e002c6b0804d072a026470b805903ea38bc70f83c7079a38947158e23014a2c2a02cc39504aa38c481f800b1ac2179c71783c7079a38947118441067200a485b8058813301ac025802703de08540d180590d461aa437e871518aa31dc13482fb0bb61d32026c2551c620034a1f824d1c360954718800d180e01347128573072630d41a78e270b7202648c489df036e387a04cce1b04b6002c6b08e17047207bc04c404d809a519c1268e1b04aa38c42dc804d001a002c6b080a30a92385c14b86d28147002c6b081ef0f8901360058d611c460e74026824d1c36003412d80a32312517c70b40a380163584711839d0052013412a8e310882093470d806b04a6388400680a303de385c5858e1e814740fc0058d61038a48d2026c2551c621104126800d207e002c6b085570146389c17e8e2300520ce41ce804d1369028e7188e1b04b6002c6b085b9009a256c1ce8e230a92385c11c8099842a2422026c00b1ac207bc70b8e1f0a92388c0528e2a801b387400680991c52387405184370099028e70e80eb03b2386c04c8e292056002c6b0804b014601ac8a2912122ee0a4402a82491c42051e14a8d6a8147076470f81a11c39026670e80991c5e028c1238e19028e091470d81a5078e11642b886951c6230c4075826d276e09241098e2102f61bbc379915b0dd6475c3c68e271c2638c482d8f4b097613e4716417b84da002c6b08c07276645dc70b82910456387c91082c0828f026471780a3078e1a5471882451c3615c461883fd01d605ec20c84211c4e388c21e85b906760fa43b486ed0bbd028e0a380a2832711542b884590baa3552051c00d013238bc0c98e250016358416c8e2705fa388c1ce8e25013238bc0c982d91c4e0bf471183390d2a38c422080eb0016) (ReplayFast.packedGroup 6 0xa2c0c591b10e3e32140a181090e76102428684d28edf19e433f876e9a772c8c1ab8b168edf35ec3b788850cc634ec52c862f14d2392c13389229a77289c5168a291a7631045124d3ba7de1e643178357088e129c9268511027235023b7cd7b0cc61dbc65b42d98c7a19e416c865490d718bc9f78799110a19ac3708a690cfe061c06890971b8e04f2103c0cf040e184c825476f819e034c470449d9d2a4e3c76f42d985de0bac17980c305b111e631386f285b3169c33c867f093a0e1c69d863d08ce0e4c6d5849b094213b44728cb5269a0b645198b3108f222ea16cd34d05b2290c4428a5914d2129c0c5908c85b30f7c9a6876f11c22bd413982d88edf18c49a6847911ee1dbc47a44798c62035c371904b0e6a184c139847915ba129c583468b81ae32da20ac62f0c6224621c3c6791881030e33c80c318820e1c43584fb05e636a42e584148b0f17145bf441b8c4e09fc3d54415973a3844527438785e619fc1758d3b018621ac27d868b1b520bbc33e841506da384c2a9841b085210bc86980810c4e119c1c3889f092e037c063441b86da34ec1e3858707a632d41c3841b20a5384e17582f30d1634ec0e5853f1ca9105617782eb05e61a2c435867f1a7619f47098587196a10542aa854d0396385424b83869c2b189c1a6c6450699161e32285869c27030c33f86730cf219f41b6857d046a10ba2c3c8e51b860d3616486f281871a2c322846705e60bac17786730cf2161c4728dc3024e128462d834d0726030c2b482b70caa0b222c3c86b09f60bcc3458da90b96119c177867f0cf232d42c38e130d82191433983f5249629b473e45878cfe32d41798da901be0bac345886b09f619f469d85870a6230d41c3937503960de4040804917e64f6c2174e13833a037c1648efd11aa3c5c79981331d750e1e1c38e54813f027c03d4e11972623549328b8290d71a2c233867f05e60bac5f088e510d537ee3398581057533865d5818b11c1195e2d3865696074e043ca4765915a2bd49328b0e8d1736a42e582f305d60bbc34587651bf619e433f849d19c11cf62e2873c959b171458147658b8a2b32345c2ef0d1617145a3468b85d60bcc6d4867f0d16221c33e82f90eca13ec670c5c519c1380e2e288f68ecb119c5f084d1021223943b2849f208e128c0e0834b20a238062a983c30a9d1a2e34588878b8a29ba345c2ef05d60bcc2e58da91c0219e47018a7314ee221c0c5926514fe310453a84a7089a1a2c4924e0385de0bac17985cb1b5238045548a871136035c0c591eb04ce24da700ca9f0cfe19e424e85c51565127669d84fb0a3e114424e4dff88624442670ca6f179a23dc5868abd176609c40c580d705f233826fec8e5093d37ee5c188d5149e2ba454f80d704e20be414587170e32460c39f93a3062604240c593571725371e27692549b770bbc1644dab8c7a501c2504da98cfe0bac1798c3906ea0da460c83f507d9365e179867323b63b5a5d2cba516760614476449d88ce2f84472849c9af74294233863d047a300c824837b06d241642d38a929ad713ec3e24bfda7f22ff26b0c4b313fd3576313861d049a09442c24d458b9a41ca1c4c27f071134ee1f7941e9a3717249ad4c6b89ca31aa1f3c43907cd1f3e1ff87ce902f1a1c40b47e788661f9a68bc4ff05f50cfe320833e998f139c9274093a1e2024a658c02527e532be32093c8994f117ca004c978c2e187c2f085890cca416c12b8070992b428c00e824913ad324e176935c991b0bbc9bc4c8b8c623cba642c62f24a502c60ba80b098ef19cc6454c6f85de4dda635c67926b10af62e682bc98cb03d49864c5b8cca357262ac4e31a2d311613e92b8899f133c9214c078086423a5fec0dd01be011461c439f8c3645fa08ec11d1bfe0e9c1cf83991bf9047608e8bfd07620eac7004bfd9fce0edc6fd411d823a3fa25fdd0c51f9d2fd627185d108a22fbe1b68428974b061c0c788b696cb062c897468b84ce44ba297c52f0d152c2e2e593028b0714c481382550b0528160ee81be828f1a1c17890d9028d26d6637864a9367139483d495b819244c2483c531180123fe02b83be90ff4d8c12142078c5e081a38ac23d0e2a300a423c0d1195d205e27293fe8e2b117c38a47e98b9a1a3a08ec11d1fe11f5e2d38d288f8b115428f479f81ae11fa3cac0d702791e4e5e3811311f11e2e5e985d917a91e0679b8efb01ee37d23b3c4dd0ba20fbc1b3842c8eb719042504759857203ba110c073203208823abc06b194d141e2838e331c691c5698b851e8e27128405a92b48dfb1654622428d84e60a3237bc2ed02461dc2379d0cf05691bbe1f0878b0b751bb60678ba88dd7172c80e46e78c5e2fba372c6370da718b48da46c58cc609e43e646bd8f821aa63af86388d2f18c46a24695819e034c45845df8d860a3c2edc0cf01a6228a2c3d1dd1ca915f61b693fa8a6f21ac69f80ed1919141e0378e331dc2086c77645058036007c5f98da08a0321fc06880cf14a513e63438e6e89ef0be458f44998876319221fc165007a058a215c043007e059a212c2010131107e05d921e8833153429992c887db039465a43eb97f642521f4c0b702510f5601e80868753275c31543a5874a0ea46d681e51e490ea60f781e31b550e967918da903d23c821cdc89f0aa10e2e1c58f9b1eda0794707438b9b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33f406484ff236618c422f86630c8a131c47c84b911961fac46a85cb0e35131e38c873f0e421f7438f86df030a42541898bc705f60bdc3258dfb0b222f021a4c2f30cfe19cc1a482eb01860bcc33c867f05de01ec345812b09da042c0b784c714b2248c4428a631d6a099c0c2909524920c52263c0df0cf2131c25789971882232a4cbc383030a099c53d897c898f2e8c4708113132d042e17586790ce619fc179807b02160d2457a84af18822b721a4d3cb08be329c67e910b1b5607641e18f8b20990b6606f8ca701b908ae31391f0821736ec32282f30216329c67e81d901ba3e2c05a86f2821719e433f82ef05e601ec345816f0ce619f408591510a51042e17582f30456042c06f8517030a3a32115c8a3096222aa0b7c67305de0bac0b784c706922b8433c867f05e6030c16c8cfd019208ac5688b4905161c7c36f871720fa22ec59c9095022605fc29184ed098a18148874ae184de09c41398d9b14e5254e99680dc8457163c1a486730cfe0bbc179816f05b2442c67e8ca70cfa42948e2854f06d2008411586b903524cb4164924503c23c1c4a943498a6205bc88583490cfe33f465390a5113e02d456ac39321ad131e1778a3285b3442c67e8ca708be0b649e5416f898e05ba53dc11301ae2c0a3d5d1c50f551f1e1e39432898f01ec06182f305d60bbc33c84ed0256131c59484b1095e2cdc6208b14898f037c8f986790f8e2b1451488b1022609cc0678997165e12e456a828b20962c4c0bf87170e3e315483e86df1642131c2038140932f033c33f867927962b540bf81030a52513c6b747c79176117475a8ad11466044c3e391b290d7044c22e907f27c1207e0898ad4821f3e2c08745dd8bb6288a2baca0f1136035c554443980d212fc21d85dc821f19148678996821b1004570410b819e034450b407b94f621ac06182f305d60bbc33f867902562ba4294807b021606140678b3902263a0c06f845f1886329c8548d8a821701ec33f867915d214a417580c305e604ac53d886b05de3c340348113021e042c59c80cf1d2646cc06f871f08be310c65394070d9640a486f80dd1dba041c7a08e4d0172026c21c911105220be42ba407b8cfe19e4574852901860bac179812b14f621ac177821315a22bfc0c280cf1e1a3a4c08680df08be310c65390292152437c06e8f411b6a393405c809b004a10e403d83e1161915d61858f3880f7207c03d44398ce610e421e8f3f1e8e15d48184ae985e60bbc0cb4ae1886201ea56ac13d0dba1b6483b907d23152a1e08980cf270204f253dc86b01860bcc17582ef025628cc5318a23030a044c0cb8f0c90d70bcc435888485b30b646d5486b81860bcc17586730cf223a445682730a1a238422f8c43194e33f406480dd051602d405c87210fba21ac315908b0ad2412447c900d1a12226c31a8cc111e915a62b48c9890d718cc31e908311f11a2e0cb85228a1b3ad410342d983b20f0c06e80b920990b0e8d981852799081e81d8cd082df0bcc33f86730cf219f48a88522827f46cc0c293a481cb3f0c06880cf14ad030e33c867f05d6030c179935711ca13ec43684670cfa127c28f9047094619048198c35078e1532061c2eb018604fc0728a6902de2c1a072c2ef05e6039445d868b1465039633f82ef05d60bcc23380c305b20394322813f040e0b0c284868b0a1a22b2345c0e50c8a0bbc17582f301860b64319813f040e05bc5408271272914269a78a22858718b41858509110a0b0c51945098d162b442848a868d1718b418582c3115a226c284c66324ed0b0e93082c31a05081e47c8bcf14e22d245878abf031618c4570413f85de0bac17980c305b2039431986410c8a04fc53488f1160e2eac53d8663285904fe34586d5027e198c3b28a22827f04fc45d8a3317d62cc209fc13f110a49c4470413f83162b543d984a9286d039616c82ef05d60bcc06180e50d1606749ea813f040e23c445688e10cc61a5a103c0df019e30bc5748bab0962081a09fca691446296433184a910d5039633f846701ca134c16c82ef05d60bcc061850927aa3064064862d09da2e845348a230cc604fa5d0cae9233e2c1a574c4b723b12b8633182f90f6514265388b0f02df09cc33191cb183104fe25b8d1c81cb0bcc17580e505b204fc5118b0718321d9209fcae90c5a0bac1798ae1024e02bc26680e509da239408482d905de030c33187e3230604fc519939710522cfc45d862d0dc61b7c36b879918322cc471b86950f2a47e473c85091d9605bc0c48dfe827f030c574862d05d60bcc33186d70f322b8407284ed027e29a444292c30952306452c413f8cc6030c17582f315d233b40e0862d0fc6460c084939705ee2ad40ff82731b86039447284670942306409f88f10a1a23842548dfb254504fe31686e30dbe0bcca168ce1027e2e84037825b04712ba617982eb01ca042416c82ef018623e45e78a7116922c3c0c586310cc61b8c36f8c190f2a2ed2345c8f914e22c3c5da86630d152b8623382f305d637f235fc98f04ce2d2203cc6bf00f11dbe17c93e08a1b0be444d42d985e60bac16c863d08ce4d5c27d8dfc85b30bac17982d901860bbc3b78a2305de0bac17980c305b21dbc33c867f1af62bd43b78ad10cf219fc3b788ad0c62119c28686e30e6a496434b8ae106ae310456b450d81ae4af43068ae9160e) (ReplayFast.packedGroup 6 0x2c5209ed25b166102761f580a704e6033403d80c305e60bbc33f8213027a2c5c59988b5104a42940898b2b08ba46cc53d87170e3e41f48c186df0e6a2ab426282d5028211f421d817d013a26c209ec07b07d6029c13980cd018646cc39087dd027a0d240898b6305f634242848aab098e2edc2ed897686930fac06680a723661c843ee807b05e619fc46190a511b248342848893098e23ac2ed8856827b01ec1798349027a23c21a4c3eb019a029c8d98717230609cc3b7807b01862d8c17d8aab221e131c992413d87d6033405391b30e2e09cc38f86df20fa198c03d867f209605040378b71214a04f42038aad175504f61f580cd014e46cc38b827320fa01ec06182f30cfe4294708867f0cfa0db420c85270b1e0f7c975910e814f04f41f582eb00f6029c0618af70cc2033433f90a515ae167456682d78c5a47fa09ec3eb05d601ec05380c315ee198417988a7019a19f4576920d267a04f417585a9160224fc31a8acd19bd04f6566862d0d1e41dc3be828f24b207045ff40a781860bac17983eb019a029c09e82d709522bac45186610316102c53b863704e247b41a4904a881704f417982eb014e03341f582d70952228c2058aef0c6a24ec2cc82671a21102e17580a7019a0fac03d813d05ae131c99e42d785e60bac90688a303160b5a09ec0a705d60fac06682ef24b62b12053c2eb07d6033417785eb096e029c8768a72814f0bac17980cd07d60bbc2f584b723b2227410982910bde2b2c31a858b21061f4c3ed86db0d961cec03cc187020e041409e81430a22029c013879d081601e22f7c64505de0bac179807b0bd622740668647033a061c2f682c91d1917b62988d968bd70bac17988ad07d603340c584b705af0b5c18a91c30e7e1776303905e85af47642f6818b23b2193c3ed873b05ad0fae1758a2300f629a40b780c3019a298c115c187096e198c316909507d61b7437087d50f42193c2f5851082df0bcc44240cd845603340b78a58845703341798ea683ab0754528416f8cfe4b02066c0cd0192030c17982eb05de19fc339816f0bba117c2458f9d06f608ac067888884573e2c6cd889f025608aa2eec2ef02de0bcc34a416f819e05ba2edc6350b32192a297c18b216113c62d490e4898f16a4263429b9ec63ebc0f18f8282df032403d82f30cfe05bc60188f1095223820b7c07b05e623c4179829b019a226c0b7864f2106163c31a88f5098f19cc33e91c51a4614c4997416f82de198c31687d30fb61f7436b873b0e8e4794179807b05de4f5219ec531011d0436050810c853b4e74189429b8192191c03d867f0536300c77e429b853a0a6a16bc5ef0a210a760c7864700f60bbc179819d05923cca14dc07b05e6033c47841ad8b8a45a20b7c0c90cfe300c06182eb035a286433082f310e601ec50d816f05de0354316829b0d1e3c143ea844b089a369450a8a13242a287214dc2eb05e61cf20d6c2eb05e605bc06181ad01ae2294330884d0b3e45a42e288a8835b0bac17982ef01aa05bc17582f3114601ec576818b1276167c89690b082df0bac17980c90cfe300c03d816f0bb6285a0b7c4a9114e035c50d40cd82de11c417582f3019a17720b7c67f05d60bcc06680c902de300c451416f8cfe0bac06680c9019e300c50b410b8a5a18e206ac89d019e2842066c6370c5a01ec06182f305de198c13c810b02de4b640d683952566420c13b85cb0fa61f443bd872305360a7406680d701aa28ac4078a2708ba450c90a86c5067a14bc51741ad85de0bcc03d810b02de4b6406182790c6e18b484182770fa61f443ed872b0ef61c8c39d829d0536033406b80d5145a28ac4078a25022611748a19071089a0b5c362833d09de13c428881ad0312438a14dc2f305de22da0b7c10b0cc6032433f82ef0c5a300c0b787d327fa25220b7c6d70b8a2cb2085c27905f2042c5ec80f10535042e07f80f5196501ee06182f302de2b84540810b00f6032467e8615098e3ad447044c7819233f439982f904f2131c06b87250e7e1f4c84f89748e670be433f8679110a298c52c811310d64f84276872b0a461cfc9114615819233f4072407b950205bc08582f904f22b8406182f300f629c4145871723061e4c9f0407b950205bc08580c305d601ec8f982f30c5a142430a82f9110a298c08993e10e661cac335873f15e9185631b82f90c961f4c39593e1110a044c531450985f209e43d4828b0e321cfc07c831282172a04175867f15c22ba458786370216288c138910f214a167456e410b82de2a0417582f315c20bbc0858ae9161e030c33e86d50a12037c58145098c6e47cc284943715fe09c422e8cff221e1c5c38f858f0c2a1cd4295921308f92c0e57082eb15d20bbc085830b05823ada574c2eb05e6032467e85dc950305bc08582eb05e6030c5748a8095eb17b41884ae9955e226c50782c3019233f42ba44c784f21c64395828b27c203240898cfd098d2b8608582ef18d12b462e293ee932f35f407d8e74903f03e46b644c79746035c53143498bda443a085c10b02de01ec06182f305de19fc33c8349098e265c34584ed103e238425888f8903f061440f84b1178e29ec538481f94b2207c5d1499785e6235675a88e1019e2962263cca719fa037413f80b50192198c2638a71110a298c31684b9030a290c1f587eb0b96293a263c6452116)) (q (ReplayFast.packedGroup 6 0xce2266c4cd0ad1162e033806d1c8515a60d0822f025d143617582de8a1316e43e744ef8c8a128486b86210c52130a263d00b09150ce619c84a68987277c6f244a780a2110489f446f8cea14a2236c6650c56109e237846d0041102e485826312a1101e26c868309f61a2a201c52d0bb2130a1f5c42713d50c8631a832087cf198c5874205834a08121c3c63101ae3f12173c6252432492c268422f845e0b9a1c1c46f018d0d2617482de8587369456c8098853b12b425489ca851b119c24f422b9d0e00020b7cffb0bce3ee209fc15f02d2137c097413d87ce477c9d84113a146007487540d58106175496440cd83b24692061c5cb0fc502767a98625180101ee084829c80f30274179807911f201ec04e80c300f203540b782eb019a2c1406782c31775033604e80c300f203540b782eb03160334089813d216625ea089c2eb027e044c04e8079161d04fe0b780cd01ae11c406a818b013a0bcc06180790c620bac3ca86dd0db21b8483b877d20fa460c09e86610cd61d94146840315bd04f69c28afc819b03540c5807b013a0bcc03c816f05d60bbc33f80cd027a25140ce82c9019e3a3409f828b0e3e1b2c20390a515b504fe137827114fe191437980ed01ba011411e413d80f2035404e80c302de04f44bd8267070504f60b7834901a9033604e8bb500f303540b780cd00f60bcc17582ef0cfe19e410983eb027a04fc115818b0cc2033c1a4819d01be3a3415f8291070e1a5c5c884ab0f061dec36686e10e421e6403c85de870f310456984b51d250d2606784ee845704f403d82f30cf219fc06683eb01aa05bc177819d01be08ac1ca834902de035417582f30cf219fc06683eb027a04fc1c3807b05de067406f822b094e063c02b8b9101a649d21c3c84d230e2152115c18f045612ac0698e928457310445f413f81aa04f4061807b05e619e433f80cd07d605bc177822b027e0e1c460413f91ae067406f818f01a604fa115c13d0cf219fc17582f3019a0fac0b780c304562bac1c38b57081625aa115c13d01aa030c03d82f3019a05bc17780d7031619e433f83eb033a037c1c3813f16d104f6061807b05e619e433f82eb019a0fac06a816f05de04f457b897711c62e7c9c287190e7e081e0c290b0827b19e433f83eb027a229c57680d7033a037c0c28c4115ae04fe2578e92827b19e409e88d901a6081c2578c41118504f608980cf027d03560b780cd013a01ec06182f305d60bbc33f86790cfa03545648b33116a2cf408983eb165631049c280d708ba1c5c38f907d0dbe1cd45568bbf08fa0f7c0378355085a34ea06ac0d501860bbc33c82eb05e6027459b8ac7116605bc6208b150816252a06ac67f05de027406680d5027a2cbc5a0866102de18c48528b1d0b2611341158cc90bb22d12115c5c5168904f606680d505de19e433f82f307d62cc206ac4ab04260bbc17582f302de04f406a8cd10f061dec3668799025a19843188b910f061cd437087210dc6034c8d9828f00f222720eacccb19a105be066807b01860bcc17582ef0cfe19e411583eb02de28a45158875145a28440c384c682df19e433f82eb05e6033411583eb00f6030c17781d502dd0fae1f5904883ab075448e891b122224644a684c78956420216ac4c7164e29420eac67903aa0b5220cc6610cc6286216aca1b142e062c6208a13094e0b520eac267030a0c5439f86db03a90fae22f8c03047a36ac0ec880883ab06140ea8c4107d5075652d81d521290fae0c283eb147228dc255841885330be43f78298898f12d42558a36898b0d0c53642cb8cfe19f4165422b813a29c2066c09d045629c4177809d04562d24175822b013a2c3c04e80c304562f1c06682ef05e6030c03d809d0456131c26284efa70250d2262c4c51775100e22e8cd1191e2ab423e84a709de16cc20180331e15131e06780cc898b46cc38f86df27aa425221dd3d12175106651d8a3703164202205c187019e46cc65c8407896a4ada1f5c4b505a9033606182f3019a0274473822b8cf2421a066c641013a01ec1798679019a341447740cd8456131c179867905de0bac03d809d0ce619fc06683eb080e102c45f8349896a21541a488be8817190433f85ed1805101e255850d11590fae44185ab10ee212425a8349831e0b56133844d225d08ae33c86730cfe0bbc17582f300f60274066822b05aa220c43988710b560be40c78877062612d43a2873b246d0b5633c82ef05d60bcc03d809d045619cc33f80cd05aa22ac44c827305f204b467c92c111bd0b5633c82ef0c82195a115cc6711dd04f60698206819b227443a88b9116a09cc633887519aa22c422f8c03047a36ac82480450ad2254a053c637221d027604e83eb014e09cc33180cd00f6030c8d9871720fa460c115813d05aa443c30282fb0226412c56f84c90b662f3216ac59d013904f68d987210fba04f2115c07b05e623c41f580cd014e46cc39087dd013a04f625992ec813b0fac05380cd01860bcc33f809d027a08ac16a90a511950b568d9871f0dbe50d45b4867f214908ae1f580cd014e04f48d9871f0dbe027406182d5286a08aa16ac0cd07d6027409e82f324b6029c16a91b30e421f7445f888f098e236c2ed885485ab46cc39087dd0a124032115d25b174505f622585fa827b030c17782f3013a0fac05380cd0cfe04f485288af0456) (q (ReplayFast.packedGroup 6 0x439488c866f08de0e141b18f8b0a62190c2c7838f09860774813458381764c62237c64711320b242c790e50ba2170c88c80e926024e1c23788510b0511be2988f5f223224f40ca87b908dd22662c7911921ca19bc2988a73070a0d8c7c58899098511be872867b08dd214625884b912ad160e2ce942910a10f06872867b0cea446429483c10b05226632181dd1132095c1594a738b3a257a52dc591123d0ea600f83a894a315442aa862520d526be2cf8591158a25fa4acc5d30f5519362a184c281d303a42cf82ae8bcb197c4c643a9803a006485585d315e90cfe123823a86031644574897e855f16444c442a18b3a2562074c0e90c86163c1c7858281d303a42c785311ebe072c2e991c50c860a8422f936b004239540768b5e854303a42c785311ebe072c2e9854d238a191c56a8efd067e1ac41b38de481d314c4321858f01d229e485582a108be0abc2a5804727be4cfc2f28a50855f163c2a6866f0cf6296a150c0e903824c0429886430c8e163c77e82a1204e07740e68047055d0a8607481a90c8e3bf435890ab03824c0429886430b1e0a841d4854b008e0c04073933f2576124c12b82ba8753163c157cb050a990a8607481a90c8e3bf435890ab14f214c4321858f0542152c02380e7267e0014249839e854303a40d486471dfa1ac4298858f0a9a19f4150853104f601fc3b88cc118b64042150c0e90a62163c2a685c30352191c77e86b114f2318c980862d269a1a3c83b82a1092605ea150c1c125be3302074c5310b1e153c88c866f01d20da4922827d128d03a62c7864301d2077c81340e98a62163c2a785d122324e1c3238efd07220df402082af059214c42c7854f0cde4cb488c83550cfa19ec2e182a118b609a448d80e8854309ec1508d5d269a4aec959860504961932157c5310b1e153c2e891190c864e1c03283a904ae1614157817a8753163c88c85310a9e17441c8837d0082492c3378643270e191c77e8da1265a019433e867b0cea478c1088b0d19820ea495d8a7309a2092c62f891b065e065c4d74b0d89264db21d4c391075205ea582c5c31915251e298837b0eb519367288cab13cd03a62cf80e88b33251c5828599178219345d74b0592ea19344be494790be166447a40e9924625d442f80e9128d2c0e00a837b16032b6457ec58f26d61534312861f0c32296a57bcaeb01b9024e049807095eb163c69b889f0a992bbe07682ba95db190c0e685e51a612bae322937295d3247c42c926512dd2b86931823e95bf3e2c6cd4adb8c8a117c53d4acd8c4e2b3256cc58f0aaa153c56bc37b113d2b2e3138aca95ab06a4032855495a70dd461e8f52959b18643794acb81ce153a2bbc53315a90cfe321837d180a32bc19f83910aee126a564d10507b10d861b0932a958f13643404ac5895225ba555c01501112a0621f808927cd0fb626d83ec84d309ec181807f04d129fe13d830304d349a4627921104d129ee3158671090d29de33284610c55024e87f80928eb7402c99f437186e20f7401b848c894b18a415684a48aff01e412045778afe15dc3ad82ad18b613f22bcc487259645cc149933e8753190c15682af0af20ea2539c64305660ac424b8dd894db18942498aa694b7301c2454a51992e2262277c0ed09dd28e664b8584945f13ec93c42218b9e0882516c5cb1eed28ae0ee8aa6870704841c14a2797ca48f250ec46924bd229e4538b4a9437096c9c84a1988962d3a50bc44b1a85211e258884694274a9c67e471589c21c52508c4e30a5126c6162814692d7020c2758164910b12c444249538d0e06540044147832a051a27bc9531506254c27b8ac092a72b7417c8a94819b03341fa494b837a08423c2d211057513263c284c8927f2c442258b16927724ec49f840107fe396249fcfc70812397249dce5f1fae10147e4491b825e059a488c12f27cd239e9378cff0382032462692730ec922b617988ac91c7098c4da48db98e64bc246cc21b1201235e3d787a49187061418a48c1862207fc12d8d38916b22748b448b38baa48e2458c2f718f522b62ea80830481229e2258b58914b12a48b448a38c6a1b4a44ec65f16f11e361bd8e77091508662d7854e83470bb460a4075828a065a016c02d0432068c03a91c10f1922660ee928a8c2b485c2ce8c6d0c29223e13880c9221d222634382f122b122160698d0690eb171c66c48738ba22fba435cea11af2079474e48658c6e4e42426c4db182d20966958eb2901f36440f18d8e9013040407d8e7081f30e946ca810301f23b940f18d908fdf359c72880fb0a0d1f3e2ec8d448f530bb487e476f8b221dba3d0c5d310c91e7627d8d4e8f2b174c81b479385f24d44803476f8c6a1dba3c1c5d914dd1dbe2e285d91369029e13880a68ecb0bcc04185d504851cf617985d326291cd627090a48e674eb477b46598c761962392c5c50bb217ca36cc1ef1ba51b362d693ca8637011418d46cb8c6a18dc49845898c4e18742c4825524551b1667a8c288d2b17441ba84e722491a2e0e0857c85173214145860d0c2647f2062c0c52459195e2d6836f0caa19d433b8c3e8c2b172c68f45ef8bca07822f6c66725c647d22f5d3130902301a2f2c535035e153a099c13319e504e62f285f11f7904ce7248139026638e22efc25313ad148e34385228b67094c03845ab82be01fc0974339872e) (ReplayFast.packedGroup 6 0x13848528a9482df43ec32f8a8f15320dbc2e3816f0da618d455848db85421e4e32f85c50dc91a6e5ff8abd0d362ffc15086370c921f4c38c8beb14dd1a6e46d894f054218dc32487dd0e8e1f4439187d30e561c645ff8a6f23361a6c47389e3251225c234dd26f05421e4c34d9289136d1e4e48487931285239e15086370c921f4c38c8bff14de236c509807e91b72ffc53782a10c6e19243e9871917fe466c5d98647054218dc324894f0fa61c643ee8747058e239c50988da91cf0a845ff86370c92253c3e987190fba1d1c4738cff01921f5431689650b963ddc60c8978929f0a8431b86490fa61c645ff894f164a27049448a6e964b2ffc4a782a10c6e19243ec86ff0fa61c64537919b19fe49bc59680c9038213a49c6911f06aa0dbc5928c21163531662e28a4a987f197c316868e987b14c4922469b8c6e49bc34d81e3263d30ee3b28245115930be2d48bc291b749bc67f81c10192236a613c6890f41236e27482f30ba64e3446d836f00ca41940bf831504b63edc126823a9843015c22483be982f4fbc48c4c1595da048c2fb4bff854206b632f81ac97ef447c6008bf381b6036444f4bef98fe4d1c0144beb9a0223da5cfc073173d278e8cd89e2979711344ec4b9f8892104a5cac5d916152d8e1ce8df296970344069887690fb061443e4b2f9a0229ba2bbc5310aed2c863189420894b187425243218b8a0c8258acad317e52c4e2d48bca960716a45a549b38d0e26ca2c1c4810b05068e26f81a280b316b402c4aed803a4d0a574c67118ed2b4e2998aec8b1701a42c5446388c6331a562c16b18ea05b48618c5894fb197c65f4a678cce47d252dc01d22bd27862e291fa8ddf171c37740eb8c6e03aa4e4c66319d90a7614e8f9e936f0be44db487d831e21f24d7c44920110a764e4829d096627824c3c5d10a9d0fb61fa83ec8f5b18ac3d68481270525be15086d292af03cc781493187221632495c6651629211e305865f24fe211c47b48a9a69a45a2428c01d07222d8a345c6630cbe2bf461388a900e62b920b7c38f0c82117c3898c0c827304e40b74591832a139449e80b727cd031633d866f0c564c4c06242a18b22167c15080e917de24c22ccc6630cbe29f2150cb2f17d6163c59785910b3e214415080e9130e197c52d85990d1521462e28987242a4ee2150c2a10b3e2cbc07488510bca2e7c4958c8290a30a84272859f165e255c852885092af2c4c52d492b8b3e2cbc2c78bc309622142345c637165e163c4d7892b1aca1a2c562492b935e4aca1b8c6750cf208ea180c4e921490b9e116808885430b9c52d830105422cbc2c785311256138460590a700b20dc476b492b85ce29bc2e2865f01d2167c48789190962320a173c2e7165e03a42c785910b3e25bc1738301165e13840748b9485cf0b9c2cf88510b3e16440748859130e24c4138865f285d0b9e597921501d2191c06f82c50b3e4ee4173892b10aa299c42d492b84e224ac4b880cf12ad24ae06b8c3b28590b9e59792150b3e4ee4074862d0b1e212c49589330cbe308417349578cbe2ea2180c30112ae296a180c3010b3e164459780e90b1e255c4b7c7eb055e16624abcb2f06024d9433d90a5165d0c065f783008b330dbc49889870cbe255a173c38716424962150cb2f05420db42c794230a6a15f42e882e70b32139c5814599965e0a84228859885430b9c4ed8b2f05424e4c2c89113165e0dbc2c78ad312ae2f0c53549578c5a19ac138872112ae0a22150cb2f0b1e0a845e18a5a8543167c2c882e713b62cbc316858f17862b4c150866b0e4223d49cd896e95a7163c5978bc30b2203a455c45d5830e14422ccd21506010b9e597858f17de0b9c2ea845115a60c02173cb2f0b1e0b9c2e9942708ad0b9e5f7858f14b6174c574859910da13ec26c93c305ce15322cccbef01d240942cc4bef965e2fae2c78bc3871e14c45e18b4a97cb3bcc07d8de886d70dac217450f97ee143a09ac13527ea35a4784427984f233125ecc6630cbe250a5e8c4b1175d2eee25b8bc896072c0c0e64bb78cbe49fc2548bcc95472ac42548aa2824b04948494ba190a6171c42d4b9f89d22e56320838f08be1c4c6014b91803a2d8e23492b496b32adc2548aa896af197c55e4b4b8c8234c234ac3750d292d0617985d316812b86570823a968b035c6664b418eca090c03e9368966f0b14599c1a905252cbe2ce859f12bd2cae1f68c18965314c4320845f194e442c1b485ec964f14c45174b2183820d5488c4b17808224f24e7c5c50b9a273a58ac46724bd2c4e31b827101a612c46844b0d832a01fa582c36926552bf6331865f136d06860d082ba95eb0bcc6164aed86ce508a19fc24d067d0ad606082b48b0f172c2c349df8042227c4ef4a5b8b3e296a574c9af0b3e4a0c4284ac58b220aba180c59f060129ce06c80db073528e62358aea928f0da44a34a2f86ea508a4abc1c114a11a56274858f0ba21a549fd80d915f9226662d853526bd15e6272868720e911be436924b145d0abe2e285cb17290a8632f8bd081d303a415784e10b1e1914852845f194e0a847a98c430a620da472a933f1dfe01c42bc82a514710abe2cf846f055d21462c8896e8f570fd4436446f8b1e11bc53987ab0a96441494647ab94e611bc29886430b1e21443d5838f08d603b425048519a46011c576446f8b1e)))) (q (q (ReplayFast.packedGroup 6 0xa8413081c319523d6c4cc84b30dca33124cccca913321b945474999995211245cf499388a6322c4c988b5089a352c8b44993934e272c4ec91f90892352a362c453054218b466c8a3514761b1413089930966266251dc449261228ea645c1c319153366150899b933637aa63bc5cb148d26b64268978924f45a4372892f0966249a44dc2a1031a226a480c2a11b0e114c8b488b519da354a47dd04f11f5226e6c38647058a226c66c889d0dca249a44dcd87113523ee47d912b122d226e2299169116a33b4686478d81ba33f2193c5d30485063627090a50c8e0b14270816f0d0e06341778c2d0c420a4c0328484831b191c16284e102de1a1c150808b0f1a11542948249064e091c125824500c631dc34080cd1bf639847b291711b7e4d540c68fa08f1b1e340b784e10116191c16280630542240444d8c391832151427c8de89137276c889889b135924067308f651f6637cc10d81ef097224023c6c4e1214a13840b78dcd05de174c6668ac72292188430f878d011e01844f586910d6e090a6e6c2a10c8e0b147ef816f09c2373427c8dfb8a8a442a6e6cdcd054222a26f6ca430892293a6f5d04f22d137a60ec83ec9bcb2f648b449058ba613e417789eb0632023c482862705c137762e285cb16a212cc5c74dd98b8a172c4ea4dd1895a49fc6e7c6e5155126b63728a9e9137444c3728a95089218b437286cf0e02226c4d6910b06aa39fa5cfc6e5153128d652384b31469292e52587d28ab3156436b49d594de23446808a9a932b18b436b865f173521a63bd87510c5a1b5c305889d08ee279c4708b9f17051e7e4ea85cb0b9a21a43cf89949b9b172c2e6899510d203ac4d24d4996e211245c949c78b9617346a489c69b8f19045334dc380ca3eda6e0cf7712f926be23b89ae975b191431584a1054e01c231ccd2b0b0e16f45528bad0c7225c26ddc785203d36b64f58c8c96c312c46d649af9662279c5c189af16c136b65e88321176536ae2d79173079e1eb25dcc24d177136a625c84b116c136962d78550958f1a1c5634d9f848a0c5c16f4d978b8a4b9a6cac4ad2285363e26c84d28123399c7058ed11f4e3e5c7dd802b03d20242383c91b007e34ea205c7070815228e451916888db227c23648a39146071a0dfc62b037e402a4e1c85d12ce01cc485470784ce270a10ec21d0e0e4c426c5c3670d350026123800885cf00fc1734aa3a2d22a8c36948d787c2235a4e1c2611385235e63e88d70df9250e9fe92810df9131e4a184c69b0f17342e589029af711441f940d589d6035268fcd1f123527de2e689f68f7b1ef42fc4d798bb229f22ffc3e10bfd233622684491199107e010841f016a127a6b9d3671d1636b40798ed89adf42e4964417193b645a2013c02702e135a61158e9a9ac7228c5e84d5d8c5a1a3c57c877d0c6a2f045d7942b11e92a8e31a86371545353e25c91689a3f010469d48b99a3e22e40c788ee9a9312cc4ec43e987d21dc26a2c3e920ad22e668f88b89a8701cc8c841358a0e03cc6b340f781ee04d46c34d4187a610ba69dc089123534c6332903c9a5747a45d94b6fa0022dba5f2cbe51f81347e0c3818516792b1e3328ac69a3b040c79a4d118f163522684d0250c95334624982b698ef19c4332866f00e2502463b4cc599a22a222c4c3910b1104f6202813c996733146594d07832a13cc0b689530ac6095c822416d82d605b41f290c30981341622a852892af3b444ab8e0a9a07416c2da92b4893b17841c541338266358a07bc49d01fa03dc73d4a1d9eae28740104cf99d923b147614cf5849e5042679cd7303c635d2676c44d0892258a670c4850cf6154a66cc4b9096a260a3c0d16b0f012dbe5a9844b16dd04d69c78d9e826704cc0f2813499a3112c5474cbf997e3722666c4e11aa9332e7c180fb1dcd31b66f68c6c998f373c1cc8dcc8ab7156c2ae855f1fa9156e7be855b1f1133166628dd107623e3a662c3b70756373265fcf7d07463e0265cc24704a60cca36cc6d9215e37040f48f5c8db33dd436c8f50904b32e40f4882499733a940798ee89967374c7c883af1f290ee61dc8dd2995f374c7c983a31f2932ae7d58fa9073a377a63bc42f07ed0ee67c8839d1f250ece6ee8e0d0b7238121cbc6ad0b6e0e5c34643ad876631dc1dc83ad1bd531de6f983af1f992fee5fd8c7721a237ba647c37508a504e609c8fff1f7617a47fc4c8592ce0f844bd4c6d98da3f2a641c20114f931de85f83971bd531d67ea8f890abe3f92636cdf1073a3f421d9cfdd1bde0ecc7e447ed8b861fb44ed4335866a092419846bd8d7a2c2a634c66509be30b256fc89f15bd131e88f837509ce17447ce92c9007e131ca0d8084890f1184243834509ad308631a81c697ff04840104beb8b962a6a4e0c4fb10da119c4e04b2f951212cc54c4b2d8192303a592c3571139284e93f86d293c7447c1ba941b0396131a4e0d24b243526de4ed86e492cb191c2d7494f8b5e4712161c1ff0585250e1ba884c91cf197c94848db8b8a1b4a34dc5d121aa4fea243c461268105be34d816f090e12e425884b715222a9439a8ab2890f05bc34d84b11766121c34d84b7097205bc46d873516f1236e31b82a10c961f4c38c8b2f11d9121e34d84b102de2ecc0b786370542117c2748487111e29ba0b7c8db0d3612c4554869b096e12e446d82a102de) (q (ReplayFast.packedGroup 6 0x1a3c401c5c51005212e2e9889f00fa3232401c5cb173520062e58ae48ffb137c2e982f302461b149198da10636109c9e7479f831a18dc67287db0c8e06343cf89e513b62bf48fc47db80a605bc19ac1950d0e0bc432382c506691e7e029807f02de26cc22289db0c6e0a849c8825b060a254a39cc07f032a13941788c148d9f0dbc30a46c589be048c9e3808f06e60d8c18292ee8bf7035c221cccf2416192214dc60b22d106b6150916880a7014c0d6829b15522d5c21d84430542283c2ebc0d705ad110e5ab843b054218b444b8871111a212c22188630d1e1b4c0e19286888705bc17785d3158e224422e83e108862c2444a44438ba614c4278808f11160d54256926b08190a6e0d6843b00a60a84323862d05362a845528a970896197c6648aa322d2175c5898738887717145f5429b853606b4150843b140e413c452443b81ae499416b865f15650a6e0d6816f0542191c44b888d1126212c2e284a90896193c2fd91850fa61f6417785d304b61d4434e843b0e4a13c444a41ad854218dc02981ad0b0e284a0d6c2a10c6e192c3e98719031a4e6c0d681e58b8a172c46841ad831a0a8431b864b0fa61c649cd87d5187e23da0c6ca6f0b8a0a8431b904f0da5062632787d30ef61e7c434418188920152075c2c51b85014e029836f0c2a063415080eb030212dc0c441818c6e06b4029836f18720a8432587d30e3207940c086370c961f4c38c928913b627b436941e58c6e0dbc61c82a114de297c46d41ad80a60dbc30a818d05421b2c32587d30fb2079434e86cf0ffa1c641b782a1088606060478625273103ae029836f0c2a063415086470d8a023c312861f0c32426c3ed829b04b6193c3e987d90e321a740758801030206b454d8dd902f906060c08a98900328243b78a6e81d7193c3ec869d0fa61c643ff8801100617144a1817d01d6233a401c9d50b9605f2400c0eb11d6250c47647ff835a29ba3edc05306de18540c682a10c9e1f4c3ec81e50d3a1b3c3ed87fd92522c8449947db8542014c1b78615031a193c3e981e50fb21a7436787191bb22fc4075885a8d9f245c5378b95123d1b16150805306de17ec31b86490fa6110c4ed899b191630e44f691688c2b16a488c45fb93b618b432787d30bf6185464589a91642269230ac99111ce29ba2fdc8fd11ce24ca14dc2c50535110e38c863713b618b447d8cff0da60324330865f1359079648e861512c506263168a9913322acc3ed864a83032c84559405383021b142e9818d02de0a840298189165e0bbc323862d0b962adc259844b113a1b3c61487010ff906260298189031a07946ee84428ab3227436b4443854218dc32587d30e3218b467f80c9183215620f2c6c50302172c15086370c961f4c3a885d302de0bbc02a8449113a337a02ac6470885014e36285d302de0bbc323923306f650741268355031a114c0c082a10c9e1f6437f805500a62a6454481e50b8a2a6a029c0550542193c3ec86ff0d8a174c0b782ef0c8e48cc1bd941d049a0d540c68453031206042fd80531002079622683bf230a07bc0f48f4e80a7014c2e28b5080a70a8432787d30e3249bc3ec86ff0c8e174c919835508a611341de83bf06fe014c0f28cae8bf718dc02a818d04ee2e3a02ac2a10c9e1f4c3a886c50ba605bc1778181031a01543ff85cb116a193c3ec869d0fa61d4432384470876096c2fd47ff8c8e2a3c22487fe80ab172c0c48055100322748fc40558c8e1b140c485d324660a8432787d30b961f6437f871906aa060431b926f089201549c84189830205bc36282ef031a06245008a0713fe403c25984470fa61d442e982a10c8e1ffe2e587fd230906260c6818102de1b1417782a10c6e192c3e98751031228d42e982a10c8e28ec2e584428ffb096c21d47db8b8e292a0c4c2a10c6e192c3ec86ff031a060436285d30c8e48cc1aa818910ee233447f418983120a8431b864b0fb61cec98485d48887286c21dc243047601bc12f824d082628fc6dc4189854218dc325818d03021b140b782ef148e1f6434e87d30ea2174c150864718ee28ec8c2825b14de090c11d872500de097c1268a65082636e41aa8eda83031b1421d87fd042606340b7830d0542214c2598ced0c9e1ffc3ec87db1252200c42588010d3a1cec2e5933725622c2c2fd81810312110c85d4853913a25542e589268fff0a8431b864b0fb21a7421d87fd0ffe096c9dc8853236e2552429c2a10c6e192c3ec869d02f91ffe31b843b04e2063436287fd0ba605bc177824300de4ee43ff939510a51ffe15086370c961f4c3a887190faa18b467f8b21116a3ddc0648ced135a0d5420947fd831a0a8449789630c6e192c3e986159642260221dc18d0d8a084c0b7830d054241bc48e87fd0ffe2454424890f122e193c31b87db0e764cdc0c081890c9e1f6c39d84470b96461421d86148d8b06344c986c504b60a8431688650966227444d8a89198a4ba244dc4b3113a271c3724865831a114c44d89930d8a022c12d82a110ca268c4d38a9911262a3c0e1844900e6393a4d1c6370c961f4c38c928918f2268a432ca3518ee281c51d886493270a840c689db1136264c66c49cb8c6e3a5c94449998c6a18dc55846c59136063415089db0d8a264c4cc89a3939612cc44e86e51345272e4d3863722121b940648661183227a24ccc18d08a6) (ReplayFast.packedGroup 6 0xcbe34385d305de090c181832f120a0cca045cda900930124135808a8d173e2c44c4215a69a0852221c5870886221a045c08b13b60a8439c808b0bef11544d9417d8c6a05f495044f5832a13941788a808117022c135804888cb444c10ad1690b0e2984443408b80a6085404544318cce09ec174830323c618646cd408b809209ac045417d82fa2f22154c2470045022e4ed82a901160a8432385af0d1645a2154c04900a604fe1228c4e8093014c15080490a62190c39182f1027e174c11d8243011e01f412f81bf06d209347c58a771dfe18e4229829f05520a4c6cd42a9865a0c6403887a0853f155c6cd856309ea1a4427985250d5a01b40b68431253906fe321837d06860934128858c827f1c8c0298049027e06fc15441bb80ca0dec1b486430a623e2c53b8eff2206251c0dd8218837f13a417886430a6222240ca8953053e0c0c152824f14ee062401a87290cde06fc6608465087d04fe391864700a6012409f9233055219ec33782f10a6222240ca8953053e0c0c66090130bee316c097413f8092276c39180530c860a8409f873980fe22a209fd06905e21394444819512a617dc14f83032632428c09f804110251c8e02485310e46174c177824313d6023a394c6870d022b1c8a491028e47014c02482158a6208542b4421984fa28120ddc643049e09341088251129606ec957849317b5085613d8c5b14fd012602986470092086417882150ba608ec121807d0a0515061268f5f049e008a281c7cd06d23e2c12685af1ebe1864425824f15dd085610c864700a6012410a82a980fe15a210ac2f109d21a1c4448953053e0aa4152824f0b5e08542818da50c4a29cc9fb45038cde0dec2a081be8433191c262864700a6140c10c856985420ffa281c05300920a8432283ff05d20e6a1ffc9db11510e6e13d830324d22ee43c284db00a908562a7861f0d01015622f8c0325960152048d14900e101560ec8af68093191c02a80490b5e2d02024c647009216bc1508fde8093012402a807f05e2014c150864708a616bc7fc85af1f763da40988091073608447d382150a0636947f685330aee0fd41558ff51f2e0ffc0f189028a0719ec83493870a8201944ab8503054e0a8c62d85688737005c00d8da10735024632285af1aae0a4491985990a9e301456a93870aee252c15580908b3316bc919804126d10866174830323c6071430c821880ab191c02a84c58ba636b4919405580920a8432380df0b5e3eec768886104c22402024c0530c8e0154024888912a60aa415385af24662d042e184c500a622244a982a506060a840c480351b7237920c4c19509ca164448840498c8e014c02a818901be01242cc91f30b860a846ae45998c8e01546d2861900a6062406f80490cf64f1c47284c48093174c04585af1b4a018c30c804907120e6a262c4d90f39062602a89650aa90156029906900aa0bc42728889032a254c2fb829f05524c648518b17102501560c485d300a90d1e1a384c483130d541508188830319146a68c1080ab0bbc4f5824280a7014c0c0816f0b32191c02a89b116ae10ec150862d0dae1b4c3e9902527521c8a2ccc05500a6060421d84e905421f6c03f859922d21ca496082d68e53281c1808d608e47193c55b84b31529060602a843b03020a845ab8b5922d10606029816f0542139439185d303011c8e4ed805500a605bc0ca8b5705421c8c3698633204a16a41e04723a2d2374454a418d86e60d8c649405580aa063431b82a10c5a192c3e993b90dae198432f89788d8b1714400418d831a014c0b786c5269a015431b82a127721b4a362c4df05e6048c36293c7011e0c6c243837d068e4f3a0c6c053031a01fc02a86370542276c5ec86d2831b014c272818d0ba605bc6aa89b30c3e023c7af83cd08a90c7e8ed8b04831b0a840c680550c6e192c3ea862d1b0e37020c6c05309ca0a840b7818d269a26da0c6c1230e72121c61c41819aaa187c31c808e81d7444c347405580a606340c087db0f3e015407587cd06de377431b911319bd03ae4ed86370c5a33743e987d50e324a2425b831e80ab1e7c3ed805302de0bc40c0818d0c6e0a8432487d30ea21c8c2e991130f9a0dbc075805519be17145cd40eb80a606340c087db05421c8c3e6836f0e52174c0b787cd06de0bc4323823b049a03aa3e6c4e9011e2fcc9c6479f8302063431b82a1111e306202ac5cb08960152394c25b1726172c6a491848e47276c4e5807f15fa338a18fcf7713d106063fe8637063e12c40c046398af226cca228455079a0f3a0c0c79f0302023c298852b054218dc32487d90e161f4c3d787fd0ba6014c17991130e46161c31c8d2b03fe49744da4723854218dc32487d30c5a0634138879f0302023c29587cd0a621ff422e8853170e250c5c2431f8b0e0c7c66f418186aa1ff4029816f0f3e174c0c69149054218dc32487d10e461ca42bc9113030243948e285e103c2218c2c38d2b136a3db40f18f9a90c718dc32487d90e161f4c3bd914310a62e1437e8b8690a718dc96b4181854219243e987510ba6014c17988dd10a6161c43184f1170601540c088a690c7178469589b51c1a07bc7b5485386aa0a8432487d30ef6450c5c5911325ad1ca630f8071011e3d7c17b88dd263e0a4c8c787290ac51ff63cf80530c6e0a84323862d0c961f540b787fd269a))) (q (ReplayFast.packedGroup 6 0x1040df837d04760d0c12581df0b1903161798c688117015404586cf0092014c02a808b247e09b422f81ba816719942308c39188a251a045c055185e01241508da913b6031432787d30fb21dec34e829b135d015602a808b05e6174c02480530c8e02cc047833f0c4e1864164832f056603b4127889f00fa0902059c05501160bcc024805302aa0dcc1b18f8b0c8e02ca0edc64501da11ac5af408b82aa0154180808b055201520b8c0ed0de50556323805300aa055427482a1047a300c322837b06d203640b841558c8e022c02482a100aa1a240aa82f318d24c8432787d30ef6444c2e99169055e18d40ed83552465076e2c3914304ee172c5c3415593b601fc9a691690c8e0a7498781551842238a045c05509ca022c852864700a6015404582a1221633f465380d906d219140b8cf8b113e36aa045c0550092014c323817101160bcc2e981db06c60dcc7c580b38c8a174c19f82c9215a0aca045c08b0542276c059934d1ac502ce02a82ed00a61914024864705920c248f1408b8092014c323808b0ba602cc0edc08f05920a5a059c05501160bcc024864702e2014c0598f5f0ba60b2419f8541042a008a059c5d304260e541e883cd05923d8c6f88fdb01660cfc7c1408b8ad2012402a82ed00a605c4150864708de022c2e981db011e0b2419f83090045076e1768667072a0d8c1b982d70f2a084c32282c900b63f7c7b18fdb1be214f40598a6703b63e0a16bc37306c6191413d866705923f7c29e83cd14ce18ac29081db09220e7a0b8cda902e2014c02a82a10c8e0ffc2e992330ba611bc17984e520d24c642cc891a82e305c42e980530c8a191c91985d300aa199c176805304f6204c03e820b048105c602a8be3054236a4045405582e2014c150862d1006015460793930192444c16b86d70fa64b8202ac2a100aa19c426d84c5222630340648d4f05ae290a197c2c908f10ac6331865f15e1071e30f855282e3071c02982a1056205c20e3c0530542071c0b8429780f20cfc8568022842b092411d41c78b0e221c15785fb0c6a172c13b88d082e305c445181a18c02211a0b8c46f22261b4c31a88f514d6175c5d740c5a2d2180406241559a5612b48b540c58c921f4c57c8995164a49fa024c053009205540b885310c2a16a41c284f11ebe068403f867b0cde0d8c321853105e24cfc7c58583018a24ac69d41a18c8616a40ca83c082e301240b8836f25a605520bec62517e64fda0b8c15500a60a840be830302e2096c18b8147038d05c60b8832f02fb05540b885d3066206840be825b0542071e10a8c21038e0a5c3b789b514de161c44286c4842b0a840d0821486630bc42bc8ac7012106860aa80530542313ca0a81ff16c211920bec04902aa05c42e982f10476090c03e824d00a60684047836302fa3bfc7c580710412130a0d0c6450c4e2bbc425417180a60c1c198825b02aa014c15089db034205c4610829713690686322846f048e04fc27a90bd03410cc60aa8953055301fc9a682a113b6228a0bec37306c61a2a0b8c9db0e7105560248c2f009205c4391833104b6014c154830302aa0a840be4331809205c402982a906064d34150832f13b618e43e98c0f01920b5c970432f8ba60bbc86e42a982aa0124029832f06de0e441cd82a90cea19f40cc833087370e4412d8049065e0dbc30a815500a60a84191844302fa174c047862509120f54646417d93b618e43df87d302fa192a1c8c32f00920dbc1cd861502aa0a841c887d30c9610c631a8bba85530aa42a9439b85420124197836f0c9e1f4c02983910a060e6c21883fe8a07012419785030e47174c64683d5181d140e1508049065e0dbc32787d307220c8c02983ff088709ec221439180920cbc02987230a060e42391c049065e0dbc0aa86390ba60bbc121819907aa0ccc33b938c8c734d34316829e8a070dbc13d82e9088749a45dc8c3924220aec30d861919c10e6e154808e865f01246178170852f12c4695417182aa05c45db82a1065d05c6150829702e10e46627824d25c90a5e2c39283110d05c614b8170853f276c36b415580921cd40aa8c2f009105560aa82a1053e174c1778ac722260cbe6b182b18962161a14fc15500a60a7c9a689db0542358a14fcc4f03fe2d820aac0490e6a055417785d3158e0a84232415582aa014c15089db027e22a20aac053054205542e982ef065e08ec121824d11e61b649a691690b0e221c5d080d7088505c6423916882ab014c150846f0117444c0b840498092055404586470bee014c1508245264213a411e864518060dec1b480d91f164cac44f82191b55022e0aa80530c8e022c14f839b048a0ac41c844c588be0da457583ec8723191422f8b5f09fa03b469f84c50a6208641c88ce106f60082262c5af07260da452843ed86f60da456f42b19656306461c834507d90a7e045815509c21a1c02984550a52091c18e832905622beca02916c82ab014c15086470116131417884e90e46174c11d8243049a01f43e6836926563e2c29a825f0c72114c6018c5b02aa452414f85028c73174c31c87cc8e4713a4029823d0c8a300c1bd836901b23e2c44f8adf14ee19bc8a480652205131632384c50116014c323839b08be1c8c0ddc53103763382391c45f00aa16bc33d8a510a9e4dac1bd8aeb113d0e6e322866704f60ba42188c3d0735) (q (ReplayFast.packedGroup 6 0x25ac05b861b0c3a18648ee8049162a023c328836d24be16ba024c029189a0bcc4b580b7010621a43b3812f041618740148c4d05e625ac05b8083115a34e443487670a1a04ba014c08309d60bcc2e9802901aa007c00e801906ce1d9c5f792fd206e0d44333804881ab00a404182f30ba6035481b90f313ad035604185d31a2a00a417985d3137e34c428c92f310d2321a024cf31123500a60cd808309d60bcc0148c3b039607242a492fd04d634e410582d302ce012400e83511e61012617984eb010630ec0e581c90052152497e8c7f027209ac69c820b05a6059c0648251049a093c0ca817f088a14fc0e0858f0ba6008406a90eb017202d406c804925e6110c9898f57065a13b40c08633096e133c28782d71fc1143e63f844525fa0f7c3788bd2899f2f342678abb176212ac39944cf85ae143a25bc78b1a56192c95587d3174e1c64537922915650b4e34c876717fd04e661d80290a924bf40e582f3189a25ac05b84cf1e6100a604185d3191a2b4c17985d70052313405b896a805300a41358d38805344140bf808315a6175c2c884eb05e6088c127824d04a2275c0b088b3065a3c1c01483fb103e0484979816709da0f0486d82d3244e3bf409c42d3888a116490a898f0d960a8425b850f1df224ba014c02925fa0db422c42af8c62198c2e580c30f6619ac8c1817f055d01ee03d80c923661c5c38c91830e7e2304169407b89d6020c1798c4d02ce05fc03d428b8c5e0a2a157c721055d061e27389e28287033c6808187028515b62a9866f0c5513de2e285cb16a1129e24d84a308d603ba1ccc967149a070c4ee40778676101424c922500ed031e3128627018d04d609a822b845635a21cbc0170fe5086e7b38fb50436398a19bc01900be0a4c19b801900be007400f8397094e178464b82570ada01c434693470731129e19b801900be007400f84f721fe1adc25344f78032017c1cb85250d6a013c19b86670ac613dc03886910616093c18c843d0ac25044279917d034a16e4855816d04261d5a27bc019003a007c1ef84a7a68e000c1ccc5b707321ac21cbc3370032017c332801d003e093412382530ac2158c1f1807104aa46041ef905b268e428c1fb86b500060e5c2db83e507fa0144220941302ea441c1f843378032017c33986650cda199c19b801d003e1614447824d03c2095412382530ae615842ab86b50ac616cc1f1868d00d617a48c084f721461ab42538cb907ca40b45ef488f8cce0074292888f04ae09441f1856121460f9416880ef14ea0a54260488f8c3e185c35a893122d5161630f8617079e223c64b86b50b0a45aa447c2470ac609542f386b4911b191c6c580408b13162450e488b8c5a482466f465b8c76196a442c5cd1509147e33592850da513ee272866510da13ec63584170a3d21fe0ca8d0490fb117c31e92d324fa0da443bc3930e2507de2ca826103a207dc944434184c20d02438c98700810d060e18d1b06824cca17ac15705e921a60e581c90041219679d8db103da3ca20f5cdf903d607d40f68f7283d737840f58dca83cf079c4e1486382d2059405b93d690a7214c6258ec090a703fc0818d7c9097169c7af48478ba247822f6c45f06d20dec2f6481f81061d9c23089e32836289a401c68701ed20063188fc486d711441b547fd871e190438944b7896e12c44b647db8542192a291c4fb09b2148a3e8c495091e06d23e6d31318c5105e20b92c686bb04041ae80fb1cd91e866ce8d930f4231946c647a19b26207c6b840f981f21b6210ec25d04391e7e6fb8997020203d46cc4239849a091c11c450d849214323cec1290ee11e5633a86530aa903de2e8901681e335cc07b8dbd1da607d40f580f11b211e160cd80068ee711245e5405580aa1dbe1ba93fa8e73447c02a47298ee619dc65246cf809e1b3a391c3d10d1d1c1646489d104ba0882381c5870ad2310a10ac20d04291bce2f086b4821f0dcc1b1810f1a6d1bc629689e08d9f06943ab468b85e621fa324c24d04a60b7a31cc53302e11826177831d15c1175e8e2802103962c520b8c6451f1605c4010410f81da043a2ccc5d303960dec91945878ba614d40e485528ad318948ed900a8a83076478d44438cca1374459441b833a106c22143c18c8a0f0215ac2b50c55148613f91ee8a07328c3df44f597aa4c8c5e9852d14f902ce3328c3901661312107c461041d12461ba869a841f199494c820e890f33242f986090c021bc223cc62f0c6228da232cad702f9118e29e817c888717843178d2b194110e62a6854f008e130a20dc62f0c6221f451443ff89d617449a543d18b9a171448443cd86ce0de47c54143a0f2050a115c0010456086c75543c184fe4dc21cfc4531d9d0e6e0ec8462872313a406d831b27ed0e1625790b486fb12a452c436186064632198c3610e050cbe08f905685af12c494742afa366256c9cb42a998e603bc141939e853b47448b08162840b1c14102429b896645a20ddc4fb03750a5e1ea8c8684ef136c2434219803a28e210ac5390431016602c8656812b199482d809483bf16a4564417782ee10e20dfc27d083506ee26d8bfd1831055613882731249022e130822080a7328c50a404985e234c2020c64700a6012402a808b008214c48ed808f06d23e2c7af8c3d11ba4cea020c0550a62022c04785d309e2014c03c8643190e) (ReplayFast.packedGroup 6 0x3c9c0138dc900163e0401685171f0a13fc7c181011d460034729809b00963c3c9ab81771efe296c6bd403180163e041028f27005a145c7c28451006100b61028f2700163e040068e53004e37246658f8302023a8c0168f71016a06640cd8131061a115c3f58c631e9a3edc3cb402d80163e0401684510492002c7c082051e4e145c7c2803189fe009c6e48ccb1f06040475190db016a0034729809b00961d6457d932704ca363c82e8f0f02ee3dfa016c2051e4e009c6e48ccb1f06040475180b5001a394c04d800b1f0206642bd8131028a3de4787824508ae3dbc3f5802d18c63d32013c00b1f02081479380270a2e3e147c190a91ef6018c1e983c91f0e3df49da87530dd244548828ea300623d32013c02705b900ae06f80dd01761212013c00b1f0208147938199004e13ac22b402780163e0485480c9040a3c9c7c180f51dce066488d906103363dec0068e5302ce02f463992032122246c77e84bb08ce0e541e48d3f1efa434c09e8f7e801b081479390c90019002e00590c900160814793800d9b920b4c7518ccb007a473a005c00d00160ae2006c00d288a3dea005c00d1ef6002c07790db002a3a8c0138f83020216c46e440279ca6002c01382f901423df402890db1d4631cc787813701de02bc1248f79104e0872005c0270492089c729800d1ef6009c0cf811702623a8c01583c10eb209f4088834300163e0c01d81011b9104467c38f7d074226ec7bf9347278200ec6df8dc90222092c2ad4227801a3dec0cf8ea311ba0b4a08bcea307820a441028f27032e0c3418e92031ef2049c7878137022e08761228f6e833f009c0068f7b1ca6087446e819f1b9200940228445068a0d0c7bf8f7d197e506482c421d801a3dec02283c1004e394c7c380e9033e007c1a283431efe3df482c931908020e8482a833106ca2d4a0cfc04502eb09240054027801a3dec7298f71288a3724012817502623e0c1db81011d46067c0138226833f296c1a18f7f13763df2013c2051e4e05d40068f7b288a37247c181011d46332c86d864502ae02d41db81311ca600940cf83c31efa26ec7bf85831efa32f4603802707fa183a0cfcf711ca615242a28f4d1f6e090c46c4175801a3deca228dc91f06332c08094031d4500360068395075e018c6e4400d9ca6067c10e82491ef20be46e4804b0142019c16881310fca1aac3a4824504961d340068f6f1f1205e40ba8f850a123b9c7878f7f017a133463942d1840a3c9c1248f7905f2372402584090142019c16887770eea178c122824b0e9a00347b78f8902f205d47c285091dce3c3c8998f7e85a30d9c349421d833e37247b88e5305a21024357876d0bd2085c10e8f8885a337241aa913d0d4e32c47db82d11d46010c1ac87e71efa332c2498f3086b33a8c05a8cca833f394c204802f00b600e401b8f4d1d460d641af8f7127e2368c0cf86af00224e9a1afc409005e0be41e5874f06be11d47c143cb881202841028f270d5e1de43f2844f02620d9e27f819886b3018c1e58f8306b23df219cc6c7020d0be621b824b1f110b7688a8ea2840b081475180ff1f05081610291151b910b4e6e482d182023e0a132cf8304ca332a15ccccb1b9109960808c731d4609ec43340279ee23d3401391ab1b45089e2f88f86804f37247db80271e9908761288f6e840b040c7c141a585da09ec09187a920ae0bdc0ff821c8303346c67d870882db059c0ff923082d70be403d4139884e4cd401040d58b0e47142d68da0815707240e5846c815301f4121409f8ba218fc33287f10a620f346694097969622fc0678a36811f215406789188093039428083211101002e7c582b88007187c8ee80290ba6000c5698f5f0a9a0db400591af0846097c2b186ad0be20f3a005c05f0cca0fec04940038ce2199401483fd0ba6084c024824d0016088c2a48227049e0944293842f07be416c222911d000644e42db8da70ac60fc435a8441005e335c04f400b809219cc311861f0c2e18842e9856d06ce2374005824321d643fa005c6650016108c11280710d5a158c2f482570d69012630f91dd0ce6199401485d30092090462b81a70016237487f40498ce619c4332861f0c2e00a42e98549009208fc293842f0496416c88e86b50d1a091c6d38561049214942c683e30aca0b448a640498a92199401483fd0426012404790cd223a40b403885b71b4e158434886b304ae094c19d8499214214943b485b90409023e01491af0ba619c42a4861f23ba084c214808f01aa016c332905b22720f7c6d385610ac61ab400191010a4a1ad421981a504ae0f8c1688175193d023e01491af0c3e477402d82650ac5012630f91dd0092016c05440498052174c30f91dd0426012405586650ce21524214905b07be023c06a913900b6369c2b083e30d5a025c001852505a210cc90740d584aa441435a408fa35e023c88285628157199433885490852416c8d790e118e2095c850825301aa33c467b8c91158a33bc65d856501560ce206ac08f214102a60b684f2811f016c1324049a35e433488e80711b4e15842b184f30d22095c0b580a90d6a094c2dc843d0d9e1492014c2f3010600a41ff8029189a0bcc4b580b7009222b49208c62809301243368029189a0bcc4b580b70106023c43483670ece4bf473e82dd18bd023e1228764809319b40148c4d05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3af40808fde807715f4020800726fa012c4c5865f17862f4c02885550cf642944b9803b190a31f403ac70f186d00ee2be8041000e012c02885550cf642944b9862f0aa2189c312898b17862f4c2ec852d0076242c9be93d3021201d437b8c83128901d6020898b0cbe270c42e8c3312410146003857d0082012c4c58bc317a61764296865f0076242c4b3835506e60dbc1b189730c5e014403a885d014a0f7c4368a17130501d6233804113162bb426f889f27a639540848123126a09e44a2405192ce0d544c585d90a5a242c4bd8075190a117420186ef00de270c63e84ed02121ec43db87b50efa1d1c388847d0ec203244c1815f102e05fc894895080972f0c2be8041000e1e2c00680510bc2012a028c00d0496091c1c5404b8096014470781ef1ed901460fa81f11b89012e7df8de703e63d8201dc0070afa010400691c500f240d47af85d306aa0dcc1b78d370a5614c45e9833f009601bc028941d15da00ec03ad37d1316259c64285d917f216ea028c06f26fa07fc1128db91316259c04c87b50e22104420983df190a112c43689828097174c03c8f5f0a620cfc020852b26fa09040ff803b12e618bc4c58d7917a500ee3c5849c8047174c2bf400da88a003400382c9220a155433d90a50afa40d401a80070082185433e86750aa214d4313800d26fa016c88a80150daa00ec18c802305be1e2c27a4023802a08448d1802280770b145e9816901ca00044e1803b04961e2c2ca8ed480770ccc12783030456049c2f0878b1d0a21ba011cb0d0f3a21b40cc400da20a15f40208007004651142aa8615206a09541238253038a0032013c079064d008e86491050afa01040038b0300162f4c02d9445003215442aa90350cf619f485280370076218c01193f1131625cc48589210bb2034c10d82510455008e5e9826d063a092c1fa802320ce009a01dc0e500023a7c0f38ebc804f00ec3c5898f0b2a009a01dc9db0c6a25ba01cc01b09dd00b69dd8c74804f3e6c7f78e691fee07442028a9c801b1e2c2058fb4800f412433a8007220a51142aa4007800e0f6c9e583d906da115a003d0490cee18f4013800d051a2f846398027209219dc006846709a20f7c31e828d17c202f4084838f071a4f2c32b866d0d0a415415582a3054e316c2958535113e34dc2f083f50f2a175c6039389007e09b40cd800704b2106c0ff804b0bca0f443358c090dc2260442d8881257d003601390490cea18f43429055005a003417b8039093e4f14823846b0a9e15344ac8373057e45d415d403980ea124c824866d0c7a415415580ed054618ac29a9055005a412433a838f2226416c013838d279618f432b86790cee19b4342889f1a6e1e540e08077271221a4631803f083609b4216829f13b6012c39f890d00722534894402da092009c1c686790c7a41549e5807504f600b424980ed054e4b8c1708d3702521e54434807e805b412433c863d2796127c9e2904708d625643b8807f02510036824868520aa0afc02890490d0a003401d8027279618f432b9055033a037c01690470556026c1e291050f29026e4298864805b0e3482a90490cda19d4342863d0a9e15341e2802d09261e7a028d0490d0a003401d8675004e4f2c31e865720aa0c2c15382a50336037c24f904708d615344ac83c504da03c2006d0490cea416c01386790cee19b431e86570d0a0034028830b00ee1f1c3e6932d10e625643834051801a009c82486790cee19b433a863d00ea06fc03b854d265a001402840778c4a411c29a8537217a10aa03ad0490d0a0afc82a4051801a00ec01390490d0a18f41e2854300ea07ac24f826d08d6256201dc027209219e433b86750d0a415401d800d00ee153431290470a6a42f4215805080ef00340e0863d0cae105482491f3004e19e433b835506da150c03a849f08b611ac4ac8d1f1b0e032434790770efa0a3c23e8a5880eb0e34824866d0d0a18f482a84930059003601390490cea1a1482a8555001a38041b9862500a314dc15f403ba0921a149e5863d0cae00ec31e8657004e4f2c82a90490cea1a1418582a7033a037c823854d078a1e8201dc94d033a037c46a8e8e8073213c4898387129100c60f2887913922282013c027091e125c1c6863d20aa41243368685005a00c4021803907ba1fd43d04031a0aa18f482486850cda0e342478027005a19dc9e5803b006200ac0149115286100c6824868520aa009c01d86750c7a19b41c6848f005a15343138497279619dc5af80ab018e0e0c869819d0062046c1e487a0809723546de403ba09219b401387d1039900c68829430805b0dcc2a1862b1f160afa013c48f092e412433b86750c7a195c34293cb0aaa15f41e28373004e13f40ce93d301c61e82013c3c3209219b433a868520aa12541a1802706da0dbc018800d005a00840ed82be8063150c3e6402d801a4d7a013c3c320921a1433c86770cda19d424a848f092e0d0c97890d316be04e40da800d8a6a3802005c00b1f0200b422c8cbd040a3c9c0058f81004e37246658f8302023a8c86d802d016a0b640ab9037007604c401893570a2e3e1428e8f0f001a394c012809b245e4c647bd80771efe105c1f9403b8a36147428b910b08421f12018c075028a480c093402d840a3c9c0138dc919963e0c0808ea321b602d4018802d028a0c24093402d840a) (ReplayFast.packedGroup 6 0xca403180d501de0aa400a8a79011207bc36c894b01c304046b340d58c7a2d7a004c05b0b2e00b40af90910aae3464342887d05e21884312846b08ce058406a800906522c34097806301c203e40f09189002e368452240f984c20b62070c63d0f9a03840c1801704221fba004c55701aa3464342863d05e218840b0846708d618a4312909110fa002407f91730f9a1eb40c18553281e04bc0f380f881ff1a1406a82f10c420584233846b0bee03fa004c253001103fe2d590c90f41035623580c1a12203ba016c0ff1a320ca4848855710fa00a406a81e100c6067c2f080c100ae03447068dd303a200b2060c55721222a548b581d101823e6207fc5570052424443e80d505e203fc054c5d308d211ac43480a9004103fe2ab86850c7a195406281b915ea424443e802901aa0784178806303c6127c2e990db01de02fc315853f04861b640f7815b01fe0e920f1c68500c6067c06284fc837318843388118833f1cf413581ea82bf274c848855710fa279c02b868505e212bc069810f02c2067c2298773056d04de63990db01de2aac0af41199a32424419b861705e2340c0388319053a2a4a087c0630d61016e02d8a6e81833cb408c80ff026d016e2ec85570bc2016c84880c103723e62060c685018217642ab85e100b618f432a9091021e26cca2781190373074450741199e5a040c6eb410f94d212d425585d90a5a290c5078a5903ca1fac52740c19a3217642ab85e100b60bc43429091065206540608f991f7a078c0f48f6b220a3832060ca690956043c07780c121b649f452c410f94d212ac2ab85e1023234ac50181d11dd6280c0e885571a56178407a80fb021e04de88a8ea8823318f427492d308be300c5af8145026e34c2087c5570bc234ac50181d11bad016e31e909104aa09340f08253048e005c00d801f0372254c2ef805b01de043c534846708be0fec0708a6f023231741d980f5095634ac6c443278772331c1d883a71f190c765268b89150e2b9a184d1b3160d0be61cd8d6e85bb036405c83e885b30b6484e8de285b3202441242d383de0d7416980f5101d07be4358cf303de07a474c42d386ba4272168c95f04c21d2a167c45f0e250ae646e917318190ade70391731d9d0ab6069828a85571b0c58342a79a8e2cd204ec54d265a191421c8347004100ae1ba84c7013a010c01542a38ac6000c136429f8c0e0a36074864a805700ac246427983862722068c4b5095e2eaa047c08f01a2034c42440f39c0e3c040798ece84ef011406e853d262509963108665188645b477f806507aa024a093c63b024d096660186770d8109062728af48473016496981ed10f9089e04e804083ab075467f4039802a00e210ed1890471086e1b78702842f12d499c42058a7228aa0fac531109507ce333926c83e30d2c875879083db0dbc26241eb9a0e22220f3c3231b3d07962ca86bc83bf172c20641db8b9a2f5a0ebc23d1df9074e0ef8614838b033c95f41bf8d06136420384fb1ad5038e33385310ba6471407185891b8d06c62d39118833f1a14272887e8323300c33b904882f7171c0bbc62d0a3d05d617692fa82db18c43f481c31f59059e296887482af171467140f7872a166c02b8ad51ba9031e18180c6809b013407b413d95a6175a09cc00716d504de23084db09ae107413b4131819e23ba094cc010081049e2d3865b0a621954836866d0d0a0dec1b4933f057d001e2d68006823707442f984870f8217f4354411786de138460580430055044606b828a821f18ac7c5909a81e3010c3b140e3a692153a063c27b1b7502be05780bda1560e4a05dc67f05be0b8c141940a815f0e4c818834f0aa502ae2998552814b173c347408185d6090c1b88081041a0082050ca2f06ea05f204dc1912742144204cc2e904160c1417140778ba21994014807f0af240840b7405188ce3302025c4eb05e6020c0b688ac805b0b3c55c40258f86464a008c1cb13bd00362e285cd13e1002e0258b030076003400383c10526002c012801101d20ea45e9855f00ee026449080511cb600b40108043181e0004069897281330044025800b000e2c0c0748bd30aba003478381ed049637d203bc04b078200ec00883a910d219140d88211049e4632028c04b078200ec0068b0300220ea443480e9000e242c0058bd30aba01446ed8df5042e092c6ef40518022012c0058007160603a45e9855d05220e5402885e11f4500b632281b319a206d2008c0250096002c148800d072a37cc03b80111cc201447d04025801a0a4c025803b0782191401f889f12b242ac0e68f8b036a0adc24983db0f720f62008c077001a37cc025803b00160a441ca81b1239a043c7308fcd004a32c469786a30d4a3f6487c86e903ae074c008835b07fa492c128802c80ef012c0068f0700ee005c00f817480ef012c1e0803b00ee072c31c895880ef012c581810f1f9a0034783803b039a010c1258c0f1d7a3f9469584751fbd01463e48cb0809730bc01d81af001a001c123824d23120a4c03b8099055a03b44ef803f0086072c607804b01d22484485805112e5026601d9189001a06bc0878acd0a9a174c8d6817a80ef00ec8c4800d052606bc08780770a9a174c8d6817b0c8a0ab4315849307b101de01d9189001a06bc00386390086012c074859517a5014606980011d5a085c758404b9be6)) (q (ReplayFast.packedGroup 6 0x121477f8071017a2eb4152809521e20f5418f820903924bda05ec05f052502ce30f80bc812f007422f809706ea0da41b780b30cda187c33286c1210e3bfc05ec393175902ce04b801d08be02be92381ec802f005c06e4097803a191403c845f047a4b4c3938c0d0cf619dc33886551b36021e29f8296803b189c13f801d23b64b4c06e8c0c810b4b4c06e401d84fe188c1f6401b81da09fc1a64017802e0dbc06f401788d603b413f8645059a086400b8095248d005e00b82190c8a007400a801b083e021c06f827f010a093c53c854b06ea02cc61e80790c1243bc27e866d21be4f8a043c46b04fe00744eb9246810b03b432282cd0432037c235808704be021409382c8810f005c06f837501da1914166821904fe492c61e81a901250216235827f07820a4c2c04017802a0184076827f003a191406f8375059a15dc92587ad002e3d7c04a910280b70f34326404f8cd6412c3908273051e25140e189b8809b29848b74039871e074c2d48039040a34da017d37d00524b42016c64110a1009e00482c4803f1b3403140098012009c00f802d005e304c4ba86850c7a19542d6895f0b4e00b4848802f1826023c42f804d09c61374257804f125a25dc67f844d0e3e1cec2ea404f83aa24da026c95f095e31242e890911166018c0f98d8502aa2d141d7839d1d9e02bc763402fa1f6037a016c02d09fe1a1431e86550b5a257c22984b5089a352c017403f809e0462017d091277224dc376885e805b1a1431e8655005a16b44c289750c7a442c67e826504ed00b623880df01a61a1431e8655212216b44af84af188e00b449493b9190100b6257844908aa3b3a00fc009005a007c342863d0caa26140ca868509ca16b4682402d8d0a18f432a85ad0d0a18f432a8009212200b42d3887d12e900b6178800912be12d408780270d0a05840169091125213fc17886850c7a19542d38137025a2582016c0d308e2257c25a84ff0d0a18f432a858f21220ff42238357216a1dfc37f83bd06fe2e440169383073d00b64af83fd09fe114c96a40278012248a00fc6850c7a19542d685a701a900260168008802f117c06e80b9262607c404a8cf513ad00262cb80090d0a424431e8655005e032400b801f035215246068501012e15d40e8852519660c9c1c981932155007e064801f11aa300c1f58c0c803f032468c801f0652018c3d0801f212200fc68c8063062e0324342863d0caa4244077801d08d601344eb8393012e18ac29d853d065615c408e401f804e005c064801f00c6016a00fd09101de424400f808505d231cc05f8770810b4fa4077401f802e1a1431e86552122007c01f80ef019218f400a80610db201340708860809b11ac07c8c0c807f02fc077401f819218f400f88611ca203d4283401f88be303481784a0802f032468c8685212209340db81e12312091c00b801b003e018401f80ef043a1eec09a8860805f18f40048d19212200bc12681b703c2094c8c48247002e006c00f83970692018407783930bbe1284251846723e600fc10e822b0f4202f42e1899f196e2ea44d0403f810a021c03c81a6805f1a1431e865500124244017811900c612f4026854701824ad401f84a0818311ac84880ef2122346431e8119097a128c05e87a0809b01348488d190c7a046403181ef0652034406087a081a300541358084809b034413590911a3218f408c8063097a0344086832306521a1432a8103002a11ac16680ff093631cc29e853b02660cac02684cb0a46295422c812e809b12f490e84fd009a144c097c11d19f222f2086d0911a320ca431e81190d0a195429f810301ff11ac97a40d1a12218f408c8063097a1a1432a81ef0a8e0344342863d0caa151c848811901fe29e4081c0ef0f4103fe3428079047e093c19940d18c7a346484884a7017b0c9428a402f8012013c031802e809f07641c9402fa12200bc077801d072500fe05f87e0805f12f40048103181a03fc02786851a32424418687a106320ca43cf81ef05b207a46c28d6d052a05e4017803f010a498c8e68213046a110c6bb84e30356034416a8a8f15163354546402f986a36046bf8001005e02f425e8213021a064c6c141038d0a18f464c865481ff18f4004909101fe018c0818119859e037a081c5250d0a18f432a8d19212235d475281031d120ca419284a703de151c28a40ff80c60e4c00e81d91aea3a9407d80ef1cd903e629e8a7a81e701948b9848c801300b4004405b85a61b62004c0090b2e424443e80f300b603fc22980f9025e046209bcd3108ce03142a285470a7615b403f8aed284a0e4c95a4119975e034c08c412f889a286208cc4ab056e015c5ba40ff936603cc2cb845481f32e3409c84531756112402b80d301a20ada079c59701ab1a1417880f90c42058202dc68505e242440168c410c7a19542c78a3d00ae21f452984af021e0584524844906ae0efc3ae87510ef6077c8a1847708fe0f7c52e845b0192137c26b886d024203bc031845301e500b634290868013165c02d8557212218f443e802d02be002407c80d5245e21da07cc2f10d0a05842758665023103562ab86850c7a1954178909101aa34c42a385450a7615b457692b5186a0e4c952942481ab17dc84885570c7a06e406a80f90aee1284315839300fe509207cd091026d035668c90910aae18f40dc909b0632) (q (ReplayFast.packedGroup 6 0x1b41138837155a20ca01ac001006a014431b881480a3000401187da806b000401188110cca201401a85db04f6014441e40358002008c07488290c8e01a403588051042193c070908500e2176c06481c105de174c41e8c19158e13c477e40239052008c04187d3017a29bc3e98035000218b406a80ed211213648ca86d681ab1b6c03480670b9603543fb8bbf028203244188187105903b63e987510db601a4036806710722f9c06a81c50fed0356014882c817b197c2e293070001020e3e98719101a204440292891029008e0118828806b00d407640238fa621043d787870e561c6436d800100d201b4033806b0b8a0c842e0883d0c222044402919925ba2084406866704f6313c181820d198215a44198bbf155a1fe43d488368003035441480010046201c01180f9000201a40338185019e04ec36f874521621fea011c0f900ce01ac13181db05fe1d0c461400180460004034806d00ce20dc3fc80bd10662ab43c786e1010502f642280ef10761a0c00080ed09c202f2077c0010ff20354011806900da019c41b88291022062c264845d1066002c0a188148047204407c884501aa20a4011868310762b0c0c586df0e8a42c4402402381de208417580d5105203e4422802310762b0c07a821f0dba20cc5ee90770efa035c26e9251105e0d5c620882a804703bc41082eb108a0004076802281f300043fc40f5843e5032077c0010ff203bc60c80c901f103be0348067106603d439886df01072efc408402389b2087c9104001908a0004011807f010501c6034806b00e22032041c023101a2084034806b00e3204481c8804804700a4077808300e2008c01481a30246162c91783f481f303844084071805201c441d40f5a3322042041c08301ea03be034806d01de20ea07ac0f509be20ec07c808301fe112c41740ff85e601a40358f11045208941288d311e263c7c2f38f150ca63c7207cd3bf196903d607a883b0246020c03840f59076020c034806d01df019c4178023106e20cc5f38ae3155901c6417884100da019c5f3876b0dea460c2e5806900d617048e988208003000417980ef006b01b4033866518e200d407a8c1a806b19940418035049e0fdc038403598e201b40358034800301b4035800118e2467401ac11319b5000606a821f000203e484c931501fe040c01a814f021a1e841e993ca821b0bb463590bc806b426408680350112006408a8c6b07e50456034806d0405043641e806900ce01ac71e824d04a238ec72385650aba39041e38e4482074c54341806900ce01ac0ac81491c7a091471f880d04c620a207fd315107a1394341806900ce01ac9ec8159029238f42c58251049a391c71d85651c8231ac82e4001843e204434180f918aa139403393151dde056417a836b0002034c41940f9902203bc17680f901a6038440c84af0f1206fc40e40f985da019c03580ff1046202c07c881a81ff31ac17684e50d06300c88582f502ba053c29490290b1503e68cc872f05fe076a07ac5b5214503be10f931481db438463840e18e5a466206ac00910890346182819920850256318923a80430c24534401d88be49f406880790062007422f839100be008c0058021058e05bc185934521b62f92010c45f1e560da400580d1003a13a49a6845f012a03640118079072200c401080d50e26301c0de8c3b0ba64714844804115b208ec618802f16de0b1412d8d0b18510356320845f00f200741c880d9004200c4011894e81a3117c79580d900f200741c8800b00f2025c1a192b50c3a1dc204ac01d0062002c22f86650c2e199c3898d0300e2436c1859173093e13041f2809504ae13f40b98563208a051a011c4e90062002c22f863d1806002438980230cce19b4311830b209207c40384023a5a613a4601800b08be18f4389834301b2301c0fa8238803b13a4005845f18e6449c06d80d9029a0514011863d25a612845748343017a008460386750039008e893814d01b2036c018800b08be0304068864122ca017c149924501aa0a140d981bd0045035606d864110a24be2068d127006245cc06880ed0182449c0a2800b18e600c407080d481db442c018845881c300c406885af01820eb206ac5e10f0103460058c73006215dc4a7831e8183002c16240bd80f230b2043cef51bde03ec7ed4053858a3f72018c36f25a6021c606845f00863cc405a8031001608f433b8c67058e442c0ce9105022900c60048031047a002c162872880633034043804325a61ae40e080c90016117c8858c39214e1fac03c910507aa088c6a280bd00120b14a18858f0a7e18ac0ec8f310c6647cc1f980b5022a05fc22b893b00620c74316864b0fa61c6405f817700a502fe1478886817b4b4c6068087220a010c11e86770016117c885819d18ce0b1c79880b50229025e01092f905c900760de857e801702f405f800b0ba6007407683ed012d007600e80bd1b3602fc2bb4097812e48ca005c01d017a366c2a1800b0a66025c16480d1018221344348645071204ac29040d18a8605f2060c0bf003a02f46cd87a30aed02fe22f8645181e0dbc621939325a602fc3d18b5e817f0dbc043d2d3181e1fac2e98079052d002e00e80bd1b36174c03c80bf0fd6303c1b792d3010e002a05fc01d017a366c29a8533012e16640b840bd8ce2429430f91db0006199400e845f15b6) (ReplayFast.packedGroup 6 0x1ce41ba82f880d714c403587df0a99049e316812682530aac5344127a2f2029208cc5cb002504564438d651b2d044e00c90ab26d62b4c9b4410d814a3422081c91f0d86250202ac05508c604a207cc0f90a6209ec33381030985041e2e68278820b412c30986e68137191c04d80b281f3072410a400389c6000c84440e1835201942a9400f814a1f4c31686d70cc2003a052c0f9014a002c39a8227038204144e980e11485041607484b90c9d038614686010c5a03843f440a581f2002c07480a513ea089c2e681c1002629a2052c0e90c9e12cc08280f900160a34300862d21f6089c01c8b550382274c0528a42820b03a432784310519040e0e591dd008103fe1058c4e81f303a414686350c9e2f446178da8814b038405240f7966632b207ac5d126a503be94c8ade81db03a400940e1a0ee1f5414f828881ab0704009c1770c0218348bd4001a26e000400940c7973227741008ae68167190c0748d3504da02cc2d480bd1f6502ce13d927b0cce330453680b30c8634d4136827b0cce49ec66080c700821a6c46e8fb7092609b405e8fab1bbe24341d383a30b9a495a063c0b30c8634d4136827b24f6199c6608549092602f40d48caa817b48044e282671219026e05980bd0136010434d83790ad622340ee8dc6817b15cc321827b0cce29e4882800518d9026e04d86431a6a102c13689fd0c8634d42b98fab039e163c06382f701aa02f45188311172e1d041d186f903f5035617b86431a6a339c6748c7b12a1031e675827b0c8614c415a857303ba173413d858f19ce33a412691e30cfa031c1178f5921aa11b49b783790731031e6758a79220a001465540bd881609b405e81c30ae63d642a49105195502f6205826d169202f42ab85930b5e3eca05ec27b17a6190c1598ce719d222c2059c0a3013729044e886431a6a02cc04d85a716f502ce3218d3505a2257c0e1866704f6330422d85310b9a18c444e858f01661534a1186750cfa1dc432c8109163a2ddc5a987050f4e06945b340b38c86163c4af826d03863d6453c86d1000a0814249927a8147290c44e895f13a6070c2e6888a813709b41688fb281233f345b18fd2803f09c41318237255a007a041c5d30006024200fc0a32005003e00f8bc7001e2da404185971671020e0008a63003e2f1c31f800f16d220d42d68059277a2e8c5de80d30956063c03986c70e7e1e640828313013614442858179086a1aea038c01f178e003c0038b68803f298c03888e9001e2da400f82a101062e8c596801f0542505c557800f16d20a3c39087dd0c9618d401c8bc080e3007c1508070803f007c2d289ee80e3007c4f780711a2e192c3e987190faa173431682890c1a1a3a038c01f13de17340078b69177a01c41808ba280e312a48899168803f007c2cf897c803f007c5d18071005223a4054c4b10bf5020e06b9265051e0bec3504071808207045c5911302f62f1200fc00f00622da2007c97d001e2f1c2d180710c9e1f4c38c801f010607049378a628107007c4be800f178e168c038864f0fa61c640208a63251227bc0148d0111d1007e4be800f178e168c0388aaf003e298c04180410ba202a447485fb174604a439c837509ce14cc0058d6e8153003c5e380830082007c5e0897d0b4601c432787d90d3a00a44f791631109020e531801f17822abc4be800f178e168c038864f0fa61c640e086c315fe020c62782c31789020e4be800f178e168c038864f0fb21bec0e0805703fa099c59c401f955e298c4be80570c86003c5e385a300e2193c3ec86fb0fa61c6400f81c103fa1b0c0fc8aff039e199c13d8cc104b6099c1308b3913de0ba40e480a9018d007e298897d001e2f1c2d180710c9e1f4c1ca804102521a6c5d1835501a611ec2ee930a801f002400785a72796007c0418b38803f2ce400785a712fa015c31d8071164e4ef45c58bbd042e063c3cd86c9020e03240c8400f92fa2f042cd807100ae02cc00785d10a76174c5c58bc513de11242ec82610bf21efc3e087af0eaa1d7c21283bf0dfa2bfc1ab8aaf061e4a4a007c00914c62ce44be826700ae2f042cd8071017a2ef4341800f088a11245c5801f09c60a8c3408de304da08c4165400f80e22ce44be8267017a2ef4318800f030a23a406a8c290cba47cc1769314801f2ce44be8267001e03562e28bc4817b113468940b392fa015c5e0859b00e20e540598aaf1a5202f456a8e0a8107020c53140bd92fa2ce41338bc10ba62f142f0826d0bb23efa059cbc112fa02cc2e989ef03ee298a059c1d1052217bc07b4083974601c45de818f089a44ec039c0d3232d01c64be8395259a12e425a8ba3178e2ef400486830c7a117c9e591a9194e442c59c908721f614f41b48bc11dfe17b41338aff05322abc7c580b303d901b61a583530b1901ae320902680d3211c2d740678bb2262a028c18f1755012e064804a806b18bc3354023949a220c039899c800321040008023061a05bc150806900da019c01a87b10f6a1f543888737051a193c3028635107a01444179015106e2f9c4e0883a80a3000490a90fb105612b441940358cbe0004011830d02de18b4036806b0b8a170430191790519008e00080230fb620440008637102a00d40008635107a008c074864f1042199c13d84b1187a20ca01ac06900d646643988737210a0704000803500d2)))) (q (q (ReplayFast.packedGroup 6 0x554323811301660b2404d40b384f6199c29885d10c8e439421c81af059202ca089c005011e43ec0aa807704f6174432385af0226053c98d869b0a0a05d20a7c08f21f601dc03885d114f2053c98d889e829f03a42a68355029e25d20aacbd90c5a023c05287d50e45028e04780a50fa618b462c8980811f05bc04783351309023e0bd892302aa05cc05187eb011d028e051804082e700140a4859d02e5023e90a90250542023c887417b82de05e64c282e90cce200c020892301470704051896882e70704a0b8936825b02943ec869d01d224343e7898c822b04b408a417189ce0dda0b0c4d100e1057e3168a1f0dad057631681a10dad050606d93f6818b0d5c002409f93f20f9c4ce8a21110629341408d428107139484485d3010613e434380c50312097c0a082f1032a0a4c14e8c9c81071a1c062802909ca42242e98009013e13c40208d110105027e10d84e52112065404f90c9045a07aa0adcaf3233e295a09ec6310fc504ee2e982eb04f60724106833f25ed04763188cc2814f04741eb8004813f0bcc9b1404b8d8646cc0e0804a8123197c04f408b94e209cc587402b800a1534048853325b500360a481a9001a05240458a790056442c1bd878c8057022c01589db0c8e0b14150862d08a604ec053864f1a1a45e2045c647058a0a4c0b7802b001a0524002808b08a604f42a485af17f6056c61e86290911056e0e486b90ad215ba09ec453054200146f98fdd076e029a015c00d09ce00aa053c1490382029c150864f0fa61c646b2813d16ae10ec36940d5839a16bc0d9925e801b0074006800501aa12e44cf8ded057a248a06ac00d13b6052415080d4801b17440a481c10c8e00140b7800d166e15e2006c0290d2a01fc0068a69282e2ada006c00d269a0a6a006c115096600320acd16f0dad053e256869f1b29053600284ad22de373a0a4c0410292241c4b2876e829301042e882a10c8e001491983550292053432f84ad0c9e2b443e9414d9552001415086470082174491983550f2605265378bb305424b1432587d30ef60e1209ec6070c6e0a24507413b8972001202dc05b000904662c9800481cf12d400240e188920012051c2a10231027e2e28104813b002c598408b8ba6333410d8b3680d705f4299853506f605d202dc5930b3a2f4a023cbab01a629a200fc3ab000b001404580a32796169c5ba4005803e0524002808b147a011c22f8c4500b619dc4a3823c80b7007c0458a3d210e028a023c14902760014338800b05a209b40798562803f052404580a300b6007c8488b18803f016c00280a30292007c3eb91b90b4e14c43f88047164e4dac56a8453127e1ab422f933e80b701ac02d895f04ce027404f873f1415027e3188558813b022c2e28b7280d7016c318889d12be099c69080050146169c59384f680b7028c0a48a6901162dac002801f0fe246e4298837503822d342e589c9160e117c949400581162dd40a480a3003e46e404e805b14f2007c05191b903821f5c31f80f70a62169c3f8895f01c209b407380051e0d016e00f80a32372052429881c1013a03dc3f880470b4e027c0e4843900b61f7c03584fd0949027605190870cda05244af801f237206a43f880470a62169c3eb863f265a318c04e92471026001409e8a6d05a209b416c409d84fa027204fc149014642440518149003e05343f891b90b4e14c4023809f0fbe3ec412a8aa6829b11e40458b6b147a2d6c58c895f029a2314069808b147a22740b689cd00522d3c2e58696829b022c297873f18b22dca0a4c0a3001205340a480a3003e46e40e0814f158228940ad89c8829f007c0518149237207043f8814d029e22bc44e8159166228941c3815b8b8a2c6a0acc5310c7617b20a7c14d144a18c45418149003e028c44e91b90382308c2e685cb137a00a4588414d94862dc40a688cb029e2a541388149003e028c44e8d2d2371053e2e589cf00522d520a6c14d0b8a2de20a6c631113a1b5c39f852f12bd05265ba808b94862de42e2808b152a2274615870b0dfa257a045cb790aae028c521863112be45ac2ca85c518b21efc2fa826721222c7a00fca4302762c7c33d867d0cde19d461689d30292022c33d867d0cde19d461689d304c617445aa8b790c6222740c0822124de2b744659077003e28b4058c12300e1022e33d867d0cde19d461689d304c617445aa8b790c62170c44e8a9512be070c0a6808b04f6232c0a781a50c2601c480d87a7100202c463d414f84ba19f42e18c5105120bdc38e91f705bd05365bc8a4315ba0d044e9413b8012028a053d30914d1028e5bd862d113a0a840a780a30dae1b943e980a51579028e5bd80a70146053c27b800302de02943ee8747163600a4463820712bd029e5bd80a316f618b444e814f16da029c54880a50fa61b5c27b8029118e04ec0a640a794de0a8444e86e5282e029c27b81c1019200a488f88c702762d720a7c2a10c5a22742e28c590da61f4c31b80a5152905360058b5c8293070c4af41438b5e02820a0c0030d0e0314120895305ce020a09dc2a1095249943ff413985421ffa09bc0a50fa603b631686d70cd2197c0768a6e809b02943e9877b01d201348b4860b240e0ac209ac62d0dae004c20c413383821b5c098c8870d861b12097c13114d104ae26380f1025504b600684a922dd04ae2e8890709ce) (q (ReplayFast.packedGroup 6 0x120400b93c3028a3f640b084bf1e3106667ee80651be606647ef400f8c8a003a002c3b1000906961da800480af015c00241a38b3600120d0c4af0009067e226800483330edc0024193877600120c5c5a10009062625d84fc830f12ec1fb418389760fe2038c4d300e1060626a807082fb135c038417b87de01c20bcc4df00e105de26d807082eb1364038417388ce01c2022c66500e1005e0228016824b049416e40f589ce03d20b7c64107010486176812082bf112c08940238c62008c60e415d836a0a120adcd2700250486141832e813f0484038400d801a027a0acc00d02b5022e006808a825f003409740c7801a031a011c00d0045019e0068066809f00340274157801a22e20aac00d17a5053e006895c829b00345b74149801a0f9a0a1c00d081504e600686be81cb00340724137801a1e2a09ac00d268904ce006906682630034968412d801a27e2095c00d108504a60068ace824f003459e4123801a2e0208fc00d1539045600689dc82270034526410d801a234a085c00d1419040e006898e81f300344f940ef801a2d22076c00d173903ae0068b0e818300345e740bf801a2ed2059c00d15cd02a600689b8814b003457940a3801a26aa04ec00d1155026e00688f8811f00344b34081801a248203bc00d126901a6006897280ab003446f404d800600349be404b801a2f52024c68f0fc641dc8c1804a805f00340174041801a2afa010c00d13f9004e0068a7080234bcc038400f8cce09ec315400d811e0044009800f001a01249a6800b0165004e008809b00e20034008801300aa0704010864700821fac0a14041814a1f4c38c87d50c5a04c47bb40218022004c006808f0c8e01fc06080ea80270034008800b0022004c11380110cca003453c90ab01dd004e009800d0146004c0958010802700340058010801b0044006803100264094008800d0fd601040e089db0099004e0088c2f001900460478011004201a4040865f0542004c4438a6906fa45a2009c011004201a404085d300ee070415085c5002502062e9807703820a849628a6f0c961f4c38c8013282e0a3c552843b01ae00a444b407789e20522034c0110042023c0348c2f029229bc0e082a1022a004a034c65f0042023c15085c5185e191c77e916880430a8408687d3004218b462c8a6114dd013615086d30026413a010c2a10c5a04343e9802124fe0562010c2a1011e04343ec869d0e162eac00880771a562aa4010802916162df40858b7e8043178469580110c8e037c16288d51d7d0046047800f00420044024c27b0a6203e462d82688023003c0108c4f03fe09ec181926905d2199c00880770c8e093406f8049240601a4020804d0ba2186429983890576227c58a921106f216bc26e8bed065602040f7914f1a8101a632381ff009202943e98719038202fc09b404d8c8e01a402040218022023c05287d30e320a8404e80a9009a12e4254800502522c1c0108039050e4e1423988eb240a23b2054c0a50fa6004404e87190c5a316457888812365013605287d300220274150862d0bf64d3470186d6802303b409c808f001e03b4008804d01520046333807f04f6313c9348029041a047c008804081db023c16b40b3814a1f4c31680b281d7003c178827b0c92480a059d2cf0dad02a69a680a50fa61c6431680290266010204ec88702bd003e323808f02de1a2405485d3013a03ac05287d30c5a003c36b84dd17ba4d3204ec0a9011e221c076816f0b8a02cc45b8b3b24ca0272076c0a9011e05bc05287dd0e8e01dc2e290b1174a02ce2e585c500522e6a054c16f014a1f4c38c80770c5a4b3c076408f816643ec04792cf016601dc31680a90fa61c64076c6d70c1a197c4fd92dd209d02a615080a5021a192c32792150c020532047c0b3000605bc05287d3011e00a4150815d0166000c0b780a50fa6023c01482a10c5a380c44380a901d331645d940b3816611bc07440eb814a1f4c02081c101d903a605984d90cca05bc844804121561eaa059c041038201dc88980b301d6172c0748ce3141d03a62e580e881d72a7c0ab8b9a81d30a840bb40b3814a1f4c31680b318b22e6a059c5cb001d028e4ed800e8137026c04787eb001a19141078226811f1fac047409b89b64294047809b008242ac576929909b619948528adf0019026e02092990cca026c0068a7921562b7a04dc0412532118426d836f0ec6122a02ac041120e015203bc077054218b42f2898d121a172447386d30fa618dc052893680ef01dc018808e80ef01dc4ba85e5131a12a42e281ac811f002c006406980d221c203bc09b00ee023c05287d30e32028c5348857019e0082051c077011e028c00590fb0376361c007409b811e199c32381790146026c2e887eb06ea48cc00586451826006c22f90ab180d028e051808f014a1f4c3168c5912e1028e53085e5011e02943e98887182d01de051808f014a1f54316807701061794391407780ee00a404dd3b90bca049c04740778146023c05287d30e3201dc0208d870382026c29880e90166316c1378289124503a66c38be3001d026e05180771b0e0104272808f014a1f5431680e90136048c07540e98082070404780a50fa61c64081812d127102ce04780a50fa603a409a409b85da10ac3e540778146023c0aa807701362fd413d86670c8a39f41fd409b811e) (ReplayFast.packedGroup 6 0x4c4c0ae400f801600342bb84830cf615342a9867108be16bc320816f2626301a006c735181e001422f87fd0016055460780c900621fac00290a502ee003c318800d051e33fc05181c300ed003e096804d0102042c2ca878302350036330800b00621fac096871a8017002c02c863d000a117c006803f059e40bc795400d8012001415f8258801718f400290870b4e14c401686750cda06442a685eb0a9d00160028059001a169c87d82b90016442c969854108a60e4c053400b800a003402c82b90b4e0864005800904da43ec1bd83690a920fd48818ade801b0014322800b08be195433a866d0cee2b2c057823c800b002c22f800d001e0dbc0328019001e0dd40068005001633f400b808901b2065457483ec80330dd4096836906de05840a686ad003214c4622875a80330534025865f02aa16bc08c8e091aa2015c0338cc8801f4b4c885800d0c8a002c22f80190036008c33d867d0ba242940eb848b01ba3b5c05b81250a6203344a5800f02f9008e22f800b0c8a003496980190aa602ac29a8023181a05dc885800d0c8a062420f402388be002c322800d25a600648529232803719bc0e3401994f2073406e81b50ce2122a006c45f06f605046538019000a002c00687eb214a00e433b86710cfe05dc0aa813301621fb40c1804b026e1784047816707c20a9a006c00d194e0dec002845f016219d433b9297246500361bd801b00861a6c653800b0262032401e804b0cbe114c0a68023009e0032007c04b0cbe04c42d7809500d90016005800f194e011401b803d01b606740ab805d000a111407a82c9029e015c6d7405d801600e409b85e10592050c1368fb4800b055c0ce837b0096197c09880050ba211640b8400588a6008c79e8db30cd600143a38098808b003c00dc37b1819003e22f80b3001e33f4609804527ee114c0a6805d0d5a006c1f64045801e304c67e80b3001606740ab808d008a114c0a68c9b1d22008c6d980cf025e0404375404581660182007c01b0166002c22f80dd001e2fdc05081c1059203dc06a400f81ba117c022806b001d011600580b3019202a4885836915be0114044805f0306024a054c04b0cbe002c09680130c62467c33580a9160e04a43a38d328167117c607836f00363cc2058c13f01a1026663080b101f1022e04e80d7014901360af8a68807713ac07685cb09ca13a405f81790cf600bc045862f01de13ac076866102b6070404c81030076045c0264099817e3bf40628d24811f04540478113068202ca036c04b029a114c7d28ff307c2031a017c013005e01d40e1810280d7189c035402f80ea1734008866700da00bc330807505da004c0778631252a19ac020827b04c61d1c3868098816344a4093409998a6400a04bc675191101d6008802080e30b8416f8109016207fc2ff402f816200ba036c57900fd00be0bc802f02e605f2017c02f0cce0bb40bc8681002201b4038851902ca10fc03a905725f205ec044407585da469c0bd824f25fd01b61769166805f01fc008c667005e174c014804b0026197c3188075002201b461380c101da02fc09e83e11a7a1bd41aa80c518fa348c0aa406d8096197c0088029005e01b407680130c621b8c39b80970212471c59480be812f00bc008804b00ea197c00986310cd61d1c0778103216205fc8df82f71eee41dc272902305fa4a9c020406d8022004c0258029005e055409b80ed0cbe16fc0b3401180ea0bb433380b102f2004461686890a3210fc105929f0242415c17180970c52187412b824904a605f40368137058204e47da407580ea02c404c4075803a020c014807501fa04340918c2f009602ec0aa41238276048a086c029010603f402585d31a46055432280ba81fb19040aa81370bc2051a03ac075189e49a4014804b005e03f407640758052020c0868075185e0552091c303031901d633382ed00ea30b42e98123189e09ec09d8389049a0d84195832d13be01f4345414788a605342ab85af02323ff203ac0750cee174c091926902a6052c13582da8247012c01480bb81da040c46b804080eb020c014815500ea02ec617814c822f112c06040bb985e020c014845301750436229814d017503f60ff81090bfd02ee1628efd1fb501d633b80830052174c9348151029631bc19e84f1288a114c0a68efd1c0e3d0c07e8ece809b163c8dd401182f202c4176804d002201c431283510ba6025c434831b0aa5013605881790301000e2e9810d05de045c10d80bb047607fc2e981470006020c00a804d02aa012c29686610ba6178409b81750b7a01d409140bb817604342e981170436051c041800302aa005412d804d049605d409b808f024602cc2ca85f50c5e140a0bac2ef0096061c09b83e1052e3b320a3c04502e902ee2e984f9060a082c05d4117802a004c0e08083051e043408b80df0006174c8828147097a05d60ba8d54828f04dc02581550e3a1c3c0b380ec821b05542d781190ba6020c00a81370bc2357c66680df1da9009e0a480ef026a31ea00ad135002a00240724015902e03240ca82f10d0e009c199893d1366065427282f102c632542bc8233002a051c00493af2755009e1838027028d033e08980cf0219025608c818b12fe216448f819f012906661ba836f08a905861b78c8e828b13840cc90a91be63f7c68e81010a2e147475e87151fc6))) (q (ReplayFast.packedGroup 6 0x440178009002e279c00c80d3034200b200bc011000e00240e185cd002e004438e82890c1a30aa00bc019001a163c37d805703f900460038011001a007453540118f0600c413385570022103c002878300621654133801714d20044017824b1ab2356c000801f14de171401185f4802f1e0c00c81a3002200c4133819f0f7a2fa2008c005001a00940d08a5880070014001400d800a003400880d3006a18c44ba82670042011c50580e90e7d00360108a69001a063c018400d8032001400b8919007a008401d801b00ae003200bc0170c5e00e40184017807a00840038a6f007e29ac2f085950bb2005c7a4403f8042038c03f403d800a23540084039800e288c1338663110e307a006c03f007a010400680391b69004600c8010807b00ec01f80411c1500460088031007600f4025800700ae062c013802122e6005c6db403d800a006c01e803e809700440c7802114d100b601391730025009e031800e8027015c6f14011804e00840038013031e0064002801b0021004e00280190025009e0028021006a009c2558005006a02440164033833e03840194039803a00e401f803d002d000e00188e08083432488a80408093001401a404591aa3612021c0570036381a004c00901790106004878480031cf4000403f8caa000201ec683000100ee31e8000807318ec0004037801222ea01ac009166100ce0048b2280630024519402f801209b2016c009168d00ae0048b42804f002459f40258b5a0002011d3ef0f7d00869e58000803f000c43d401d8b4e000200dc1a101ce2eaa00bc0090335001e00b8007130a1794491898d0b8a1a5a003c001000e005c0008683210e262400d89690b9600742f28c36803b0464070869d0e4a263200dc00100121a0c84389890032174427180630bc202b435a9221000a25d403c81a1017a09b47de4019800e000200bc00512e9005600280138002004c5348bab002a0d5461280290ba227d43f88bc90232005c0048b3f0c6227dc2ec8bcc802b004c00a8bab055a29a200ac5cd0b9627d40148b92802729a447880050006035c009828b00320d540e0801480330e1c00bc65f17990056000863103622f345e4865f0bb2171404881190516007c66440138b8a2f32008c05721d242c2007c0571b09000e0008975000e003c00180e11706002400084450d06065c508400380122cc40c280010012001c59882670316000c2d390b10e861a7469585f8801f002459882671756067c0738b648007000400493cb1756000c0ce819f08b23d12004c0090001003608c818b123d002e06980730671000e0288b3080030014009801d0002004404580030041000600880190266000400780ff0016005a001c1330006000400a80190019000e000801b0006005400e8011003203fc04e80a5022205241aa880103820cf200dc13300020054318801900350076008801901ca467a008c01101a602fa008c001003a020c00880218032467c5838159029212ac082401d801e0084081810701d5006e007804e8003006400d80bf0002004c317804b0cbe19ac390809b270a03aa000c001001d006e00c801b003a03bc05f80ed0c5e008c010804b026631ec17b802501d60bb413d8070804b009c011c139000203ac009919f019227240e080ef05e600ec0a480350e8e18bc061907d186e1c0418a817f02d2058c037807d02122ad402591c7013e174c44f8f5f0aa6163c1aa80250b72104200ec6d5003a00640158023002500ae00e80278206008402583410025007600e80ea8047198c024401d812e00ba00dc01b0022003a00dc013003618c40138020803703bc09a80eb002600ec00d801d00f6047a00ec2f300760aba00dc2f302d60abc076401781ca412a000c013000a004404d804b0266005c00d80190c621b5c3f186f50d1e41dc3d2829101ae50b41c38111019609d43088607038200cc1aa833d206a03bc0958155026e163c63e8567023a0cec000401b8096004431880551662316439f820700d1005e05f801700331714025401782660044009809b01ae0032007c013000a005c03a804b0cbe02fc069800e802f0084009800502660394007c16d02050036005904b0025002e1388040800b002c00282c5001600340078cfd182605342298eb9002e37bc0808fda802f0034031400fa1f6002c011800f001a006c00e80d90056442c00c8b0108ca19bc03f801700b50066005800d0056442c0a6845308be007406c801b0046010c00c8fdd1a1e0352015c01d0016008c00680050a92152c017802b0332014c8b982c51bde064c7ed402b801600340028445029a26cc163830b026a05140d28fc0803b008c078801b8016008c006800508be174c00e86b9003645cc1628293248e05542d78119005605140184023801a002c248800d005a003c005800508be00dc8858ca701ba03cc16280b90526491c0aa85af004500de005800d00360064018c453029a00da016c00b001a00b40028bf7029a114c00d800f006100de77a8fdb01f645cc6f7403181e60b14043402d801600144d8800b001a006c016800506160b1c09a917317c900b600e807f001600bc8858545001a00145948155058a008e08c81448037001486d4019800a002c162400f801a001422f84e90906003c67086190a6200fa007c00f008602d42418084802f001422f8641187a) (q (ReplayFast.packedGroup 3 0x3400e800300110016008800701a60684000802f005900060d0801101a6002c00380630d62003c000800480170054006801d000600ac008800704ce004c073800a8027039c003802f00c6004a002c00501bd00260028bae800700140038009003600a400c800300c6007c08780010066005a00dc01b000a0044001803501ae001c00c80df004e007e00281a10069006e01b8003800a007c00480190aae068400d80630006000469586f2800700640d08002803f001400380090032015c00f80630d62000406f8044803f001c00880090017001400c8057002a063c0058003033e00a4031801788a6010a004c005000e) (ReplayFast.packedGroup 0 0x32003400e8003000e0124000883f0009001e0038267000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38113 : (runProg 6 (evenMask 217) (s38113,get4 s38113 0) p38113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h56 h63 h64 h76 h84 h87 h90 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s38113 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4129 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R Z5316 u90 90),Z1032,Z1032⟩,⟨Z1928,Z6020,Z1928,Z1928⟩,⟨(R u57 Z2938 57),Z6864,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z292,(R (R Z4948 u90 90) u117 117),Z292,Z292⟩,⟨(R u121 Z1279 121),(R (R Z5430 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6276,Z2171,Z2171⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7055,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5061 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1579 u23 23) u63 63),Z5567,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2459,Z6532,Z2459,Z2459⟩,⟨Z3521,(R Z7283 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z762,(R (R Z5174 u84 84) u117 117),Z762,Z762⟩,⟨Z1771,Z5715,Z1771,Z1771⟩,⟨Z2659,Z6742,Z2659,Z2659⟩,⟨Z3713,(R Z7592 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4419 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1102 u30 30),(R Z5338 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1962,Z6084,Z1962,Z1962⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4968,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z5466,Z1369,Z1369⟩,⟨(R (R u107 Z2239 107) u108 108),Z6345,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩,⟨⟨Z632,(R (R Z5086 u84 84) u90 90),Z632,Z632⟩,⟨Z1642,Z5598,Z1642,Z1642⟩,⟨(R Z2502 u108 108),Z6592,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3570,Z7398,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z814 1),Z5208,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z5764 u117 117),Z1824,Z1824⟩,⟨(R u56 Z2685 56),Z6763,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3764,(R Z7650 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z5361 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z6144,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6925,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4994,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5509,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2313,Z6420,Z2313,Z2313⟩,⟨Z3425,(R Z7141 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5110 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z5645,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 Z2592 114),Z6656,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3616,(R Z7475 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨Z1845,(R (R Z5831 u63 63) u127 127),Z1845,Z1845⟩,⟨Z2744,(R Z6802 u108 108),Z2744,Z2744⟩,⟨Z3828,(R (R Z7737 u28 28) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4921 u90 90),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u56 Z1195 56),(R Z5395 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2115 121),Z6212,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5020 u63 63) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1496,Z5535,Z1496,Z1496⟩,⟨(R u126 Z2386 126),Z6484,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7203,Z3458,Z3458⟩⟩,⟨⟨Z700,(R Z5140 u84 84),Z700,Z700⟩,⟨Z1740,(R (R Z5671 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2626,Z6713,Z2626,Z2626⟩,⟨Z3656,Z7521,Z3656,Z3656⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5270,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6830,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3868,(R (R Z7765 u28 28) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4197,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1050 87),(R Z5322 u90 90),(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z1937,Z6036,Z1937,Z1937⟩,⟨(R u57 Z2942 57),Z6876,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4953,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5443,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6292,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7069,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z599,(R (R Z5069 u84 84) u117 117),Z599,Z599⟩,⟨(R u87 Z1590 87),(R Z5577 u117 117),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6548 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3530,Z7294,Z3530,Z3530⟩⟩,⟨⟨Z773,(R (R (R Z5186 u63 63) u84 84) u127 127),Z773,Z773⟩,⟨(R Z1790 u43 43),Z5730,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2663,Z6747,Z2663,Z2663⟩,⟨Z3737,(R Z7596 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4467 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R Z5342 u90 90),Z1112,Z1112⟩,⟨Z1971,Z6100,Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z6896,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4975 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1374,(R (R Z5472 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2254,Z6359,Z2254,Z2254⟩,⟨Z3357,Z7106,Z3357,Z3357⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5091 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1649,Z5609,Z1649,Z1649⟩,⟨(R Z2506 u108 108),Z6608,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3589,Z7414,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z827 1),(R Z5218 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1828,Z5772,Z1828,Z1828⟩,⟨(R u114 Z2695 114),Z6779,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3789,(R Z7689 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4905 u84 84) u90 90),Z87,Z87⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5368 u90 90),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u56 Z2042 56),(R Z6156 u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3092 u64 64),Z6932,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z440,Z5000,Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5514,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2320 u46 46),(R Z6436 u108 108),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3434,Z7158,Z3434,Z3434⟩⟩,⟨⟨Z681,(R Z5117 u84 84),Z681,Z681⟩,⟨(R u65 Z1695 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2602 114),Z6672,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3620,Z7488,Z3620,Z3620⟩⟩,⟨⟨(R u114 Z897 114),Z5248,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1851,(R (R Z5846 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u62 Z2781 62),(R Z6808 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3832,(R Z7743 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4926,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u23 23),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6228,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z7036,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5035 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1530 126),(R (R Z5541 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2393 126),(R Z6495 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,(R Z7223 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z704,(R (R (R Z5147 u63 63) u84 84) u127 127),Z704,Z704⟩,⟨(R u114 Z1746 114),(R (R Z5686 u63 63) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2642,Z6719,Z2642,Z2642⟩,⟨Z3668,(R Z7562 u108 108),Z3668,Z3668⟩⟩,⟨⟨Z976,Z5285,Z976,Z976⟩,⟨Z1894,Z5972,Z1894,Z1894⟩,⟨(R u56 Z2888 56),(R Z6839 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3876,(R Z7799 u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5327 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z1949 u46 46),Z6052,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4958,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R Z5450 u117 117),Z1341,Z1341⟩,⟨(R u107 Z2228 107),Z6308,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3320,Z7077,Z3320,Z3320⟩⟩,⟨⟨Z606,(R (R Z5074 u84 84) u90 90),Z606,Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5587,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6560 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,Z7338,Z3546,Z3546⟩⟩,⟨⟨Z778,(R Z5193 u90 90),Z778,Z778⟩,⟨(R u107 Z1805 107),Z5736,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2671 56),Z6751,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,(R Z7608 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4575 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R Z5350 u90 90),Z1116,Z1116⟩,⟨(R u7 Z1981 7),Z6112,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6900,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4981,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5489,Z1388,Z1388⟩,⟨(R u12 Z2258 12),Z6376,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3378,(R Z7118 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z652,(R Z5097 u84 84),Z652,Z652⟩,⟨Z1655,(R (R Z5616 u63 63) u127 127),Z1655,Z1655⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6620,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z843 65),Z5223,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,(R Z5784 u117 117),Z1833,Z1833⟩,⟨Z2723,Z6784,Z2723,Z2723⟩,⟨Z3805,(R Z7694 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4909 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5375 u90 90),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2067,Z6176,Z2067,Z2067⟩,⟨Z3102,(R Z6955 u108 108),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z453 12),(R Z5008 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1461,(R (R Z5520 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,⟨Z3445,(R Z7168 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z685,(R Z5125 u84 84),Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z5659 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6681,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3642,(R Z7497 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z926,Z5256,Z926,Z926⟩,⟨Z1860,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1860,Z1860⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6813,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,⟨Z3858,(R (R Z7750 u28 28) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z259,(R Z4937 u90 90),Z259,Z259⟩,⟨(R u57 Z1239 57),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z7042,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5041 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1542 126),(R Z5547 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2405,Z6508,Z2405,Z2405⟩,⟨Z3501,(R Z7244 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5153 u84 84) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1753,(R (R Z5692 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2648,Z6733,Z2648,Z2648⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z983,(R Z5294 u117 117),Z983,Z983⟩,⟨(R (R Z1918 u103 103) u117 117),Z5988,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R u56 Z2897 56),(R (R Z6844 u28 28) u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩,⟨Z3881,(R Z7823 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R Z5332 u90 90),Z1082,Z1082⟩,⟨Z1953,Z6076,Z1953,Z1953⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4964,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R Z1363 u28 28),Z5457,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2234 107),Z6328,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3328,Z7082,Z3328,Z3328⟩⟩,⟨⟨Z621,(R (R Z5078 u84 84) u90 90),Z621,Z621⟩,⟨Z1638,Z5593,Z1638,Z1638⟩,⟨Z2490,Z6576,Z2490,Z2490⟩,⟨Z3564,(R Z7360 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z5201 u90 90),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1820,(R Z5748 u117 117),Z1820,Z1820⟩,⟨Z2675,Z6755,Z2675,Z2675⟩,⟨Z3759,(R Z7629 u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4659 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1123,(R Z5355 u90 90),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6128,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),Z6918,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4989,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5502 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u12 Z2262 12),Z6404,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3386,(R Z7132 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z5102 u84 84),Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5631 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6640 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z7457 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),Z5233,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R Z5819 u117 117),Z1837,Z1837⟩,⟨Z2735,Z6793,Z2735,Z2735⟩,⟨Z3823,(R Z7723 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,(R Z4916 u84 84),Z164,Z164⟩,⟨(R u87 Z1177 87),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6192,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6993 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z473,Z5014,Z473,Z473⟩,⟨Z1485,Z5527,Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z6468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z7191,Z3451,Z3451⟩⟩,⟨⟨Z692,(R Z5133 u84 84),Z692,Z692⟩,⟨Z1734,Z5665,Z1734,Z1734⟩,⟨Z2614,(R Z6699 u108 108),Z2614,Z2614⟩,⟨Z3649,(R Z7512 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z943 u23 23),Z5261,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1868 u108 108),Z5886,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2826 56),Z6818,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3862,(R Z7757 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z270,(R Z4941 u90 90),Z270,Z270⟩,⟨(R u57 Z1248 57),Z5423,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6260,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3203 126),(R Z7049 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5056 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1554,Z5561,Z1554,Z1554⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6519 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3510,(R Z7255 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5168 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1757 114),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2655,Z6737,Z2655,Z2655⟩,⟨Z3691,(R Z7588 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z994 u28 28),(R Z5308 u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6004,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6854,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7844 u108 108),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4131 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u23 23),(R Z5317 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1930,Z6024,Z1930,Z1930⟩,⟨(R u57 Z2939 57),(R Z6865 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,(R Z4950 u90 90),Z293,Z293⟩,⟨(R u121 Z1280 121),Z5431,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z6280 u108 108),Z2180,Z2180⟩,⟨(R u126 Z3302 126),(R Z7064 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5062 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1580,(R Z5568 u117 117),Z1580,Z1580⟩,⟨Z2461,(R Z6535 u28 28),Z2461,Z2461⟩,⟨Z3522,(R Z7288 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z768,(R Z5176 u84 84),Z768,Z768⟩,⟨(R Z1787 u43 43),(R (R Z5716 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2660,Z6743,Z2660,Z2660⟩,⟨Z3715,(R (R Z7593 u28 28) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,Z4431,Z35,Z35⟩,⟨Z1103,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1103,Z1103⟩,⟨Z1963,(R Z6088 u108 108),Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4969,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,Z5468,Z1370,Z1370⟩,⟨(R (R u107 Z2240 107) u108 108),Z6348,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3351,(R Z7097 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z635,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z635,Z635⟩,⟨Z1643,Z5601,Z1643,Z1643⟩,⟨(R Z2503 u108 108),Z6596,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3572,Z7400,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z817 1),Z5210,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R (R Z5767 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2686,Z6764,Z2686,Z2686⟩,⟨Z3784,(R Z7651 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4729 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6148,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4995,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5510,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2316 u46 46),Z6424,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5111 u84 84) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2596 114),(R Z6660 u108 108),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3617,(R Z7479 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z875,Z5245,Z875,Z875⟩,⟨Z1847,(R Z5833 u117 117),Z1847,Z1847⟩,⟨Z2772,Z6804,Z2772,Z2772⟩,⟨Z3829,(R Z7739 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4922,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u56 Z1197 56),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2117 121),Z6216,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7000 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),Z5029,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1497,Z5537,Z1497,Z1497⟩,⟨(R u126 Z2388 126),Z6488,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7204,Z3469,Z3469⟩⟩,⟨⟨Z701,(R Z5141 u84 84),Z701,Z701⟩,⟨(R u114 Z1741 114),Z5680,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2631,Z6715,Z2631,Z2631⟩,⟨Z3661,(R (R Z7527 u28 28) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z971,(R Z5273 u117 117),Z971,Z971⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R u56 Z2882 56),(R Z6835 u108 108),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3873,(R Z7766 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4215,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z1051 87),(R (R Z5323 u90 90) u117 117),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1940,Z6040,Z1940,Z1940⟩,⟨(R u57 Z2943 57),(R Z6879 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4954,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5444,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2187 u122 122),Z6296,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3317,Z7071,Z3317,Z3317⟩⟩,⟨⟨Z602,(R Z5071 u84 84),Z602,Z602⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5580 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6549 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,Z7301,Z3531,Z3531⟩⟩,⟨⟨Z774,(R (R Z5188 u84 84) u117 117),Z774,Z774⟩,⟨(R Z1791 u43 43),(R (R Z5731 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2664,Z6748,Z2664,Z2664⟩,⟨Z3738,Z7603,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4511 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1113,(R Z5344 u90 90),Z1113,Z1113⟩,⟨Z1974,Z6104,Z1974,Z1974⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6897 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4977,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1375,Z5481,Z1375,Z1375⟩,⟨(R u12 Z2255 12),Z6360,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3372,Z7107,Z3372,Z3372⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5092 u84 84),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1650,Z5610,Z1650,Z1650⟩,⟨Z2507,Z6611,Z2507,Z2507⟩,⟨Z3591,Z7421,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z828 1),Z5220,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1829,(R (R Z5773 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2700,Z6780,Z2700,Z2700⟩,⟨Z3793,(R Z7690 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4906 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5369 u90 90) u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u56 Z2044 56),Z6160,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6933,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z446,(R (R Z5001 u63 63) u127 127),Z446,Z446⟩,⟨Z1447,Z5516,Z1447,Z1447⟩,⟨Z2323,Z6440,Z2323,Z2323⟩,⟨Z3437,(R Z7159 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z682,(R Z5119 u84 84),Z682,Z682⟩,⟨(R u65 Z1698 65),Z5653,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2605 114),(R Z6675 u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3632,Z7490,Z3632,Z3632⟩⟩,⟨⟨(R u114 Z909 114),Z5251,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1854,(R Z5848 u117 117),Z1854,Z1854⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6809,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3833,(R (R Z7744 u28 28) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4927,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 Z1210 87),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6232,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7038,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z5037,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1535 126),Z5543,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2394 126),(R Z6496 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,Z7226,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R Z5149 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,Z5688,Z1749,Z1749⟩,⟨Z2643,Z6720,Z2643,Z2643⟩,⟨Z3671,(R Z7563 u108 108),Z3671,Z3671⟩⟩,⟨⟨Z977,Z5287,Z977,Z977⟩,⟨Z1895,Z5976,Z1895,Z1895⟩,⟨(R u56 Z2890 56),(R Z6840 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩,⟨Z3877,(R Z7808 u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4313,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z5328 u90 90),Z1076,Z1076⟩,⟨(R Z1950 u46 46),Z6056,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4959,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,Z5452,Z1352,Z1352⟩,⟨(R u107 Z2230 107),(R Z6312 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,(R Z7078 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R Z5075 u84 84) u90 90),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5588,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z6564 u28 28),Z2482,Z2482⟩,⟨Z3547,Z7348,Z3547,Z3547⟩⟩,⟨⟨Z782,(R Z5196 u90 90),Z782,Z782⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5737 u63 63) u127 127),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u56 Z2672 56),Z6752,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3755,(R Z7614 u108 108),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4587 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z6116,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,Z6903,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4983,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5490 u117 117),Z1389,Z1389⟩,⟨Z2259,Z6380,Z2259,Z2259⟩,⟨Z3382,(R Z7124 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z5098 u84 84) u117 117),Z653,Z653⟩,⟨Z1656,Z5625,Z1656,Z1656⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6628,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3596,(R (R Z7449 u28 28) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),Z5224,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1834,Z1834⟩,⟨Z2729,Z6788,Z2729,Z2729⟩,⟨Z3806,(R Z7695 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R Z4910 u84 84),Z141,Z141⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5377 u90 90),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6180,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3115,(R Z6961 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z456 12),Z5010,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1469 u30 30),Z5522,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2344,(R Z6456 u28 28),Z2344,Z2344⟩,⟨Z3446,(R Z7169 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z687,(R (R (R Z5126 u63 63) u84 84) u127 127),Z687,Z687⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6683,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3644,Z7499,Z3644,Z3644⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z5257 u63 63) u127 127),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1863,(R (R Z5868 u63 63) u127 127),Z1863,Z1863⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6814 u108 108),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3859,(R Z7752 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,(R Z4938 u90 90),Z267,Z267⟩,⟨(R u57 Z1242 57),Z5418,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z6248,Z2140,Z2140⟩,⟨(R u126 Z3199 126),(R Z7043 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5047 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1546 126),Z5549,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u43 43),Z6512,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,(R Z7248 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),(R Z5155 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1754 114),(R Z5698 u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2649,Z6734,Z2649,Z2649⟩,⟨Z3677,Z7579,Z3677,Z3677⟩⟩,⟨⟨Z986,Z5296,Z986,Z986⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5992 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6846 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,⟨Z4069,Z7835,Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4383,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5333 u90 90),Z1088,Z1088⟩,⟨Z1954,Z6080,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4965 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z5460 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6331,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3333,Z7083,Z3333,Z3333⟩⟩,⟨⟨Z623,(R (R Z5080 u84 84) u90 90),Z623,Z623⟩,⟨Z1639,(R Z5594 u117 117),Z1639,Z1639⟩,⟨Z2495,Z6580,Z2495,Z2495⟩,⟨Z3566,(R Z7384 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z5204 u90 90) u117 117),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1821,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1821,Z1821⟩,⟨Z2676,Z6758,Z2676,Z2676⟩,⟨Z3760,Z7632,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4671 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R Z5356 u90 90),Z1124,Z1124⟩,⟨(R u7 Z1992 7),(R Z6131 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4990 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R Z5504 u117 117),Z1393,Z1393⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3388,(R (R Z7133 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R Z673 u30 30),(R Z5105 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5634 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2587 114),Z6644,(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3613,Z7459,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5234 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1838,Z5821,Z1838,Z1838⟩,⟨Z2740,Z6794,Z2740,Z2740⟩,⟨Z3824,(R Z7728 u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4917 u84 84) u117 117),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1182,(R Z5390 u90 90),Z1182,Z1182⟩,⟨Z2083,(R Z6196 u28 28),Z2083,Z2083⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6994 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z484,Z5016,Z484,Z484⟩,⟨Z1487,Z5530,Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,(R Z7192 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z5134 u84 84) u117 117),Z693,Z693⟩,⟨(R Z1735 u50 50),Z5667,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2619,(R Z6700 u108 108),Z2619,Z2619⟩,⟨Z3651,Z7517,Z3651,Z3651⟩⟩,⟨⟨(R u87 Z954 87),(R Z5264 u117 117),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1869 u108 108),Z5918,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2828 56),(R Z6819 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3863,(R (R Z7759 u28 28) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z271,(R Z4942 u90 90),Z271,Z271⟩,⟨(R u121 Z1274 121),Z5424,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2160,Z6264,Z2160,Z2160⟩,⟨(R u126 Z3207 126),Z7051,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5057 u84 84) u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1556,(R Z5562 u117 117),Z1556,Z1556⟩,⟨(R u107 Z2428 107),(R Z6520 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,(R Z7256 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z5170 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1758 114),(R (R Z5707 u63 63) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2656,(R Z6738 u28 28),Z2656,Z2656⟩,⟨Z3708,(R Z7589 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z995 u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6008,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6856,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,⟨(R Z4123 u84 84),(R Z7845 u108 108),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u23 23),(R Z5319 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1931,Z6028,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6870 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1282 u90 90),(R Z5439 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6284,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3303 126),Z7067,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5065 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u87 Z1581 87),Z5570,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2463,(R Z6536 u28 28),Z2463,Z2463⟩,⟨Z3524,(R Z7289 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,Z5727,Z1788,Z1788⟩,⟨Z2661,(R Z6744 u108 108),Z2661,Z2661⟩,⟨Z3733,(R Z7594 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4441,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5340 u90 90),Z1105,Z1105⟩,⟨Z1966,Z6092,Z1966,Z1966⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4971,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1372,(R Z5469 u117 117),Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z6352,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3352,(R Z7103 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z5088 u84 84),Z644,Z644⟩,⟨Z1644,(R Z5604 u117 117),Z1644,Z1644⟩,⟨Z2504,Z6600,Z2504,Z2504⟩,⟨Z3574,Z7412,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z823 1),Z5211,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z5769,Z1826,Z1826⟩,⟨(R Z2690 u50 50),Z6773,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3786,Z7680,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4731 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5365 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2030,Z6152,Z2030,Z2030⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6930,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4997,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5511,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),Z6428,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z7147,Z3428,Z3428⟩⟩,⟨⟨Z679,(R Z5113 u84 84),Z679,Z679⟩,⟨(R u65 Z1692 65),(R Z5648 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2598 114),Z6664,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3618,Z7481,Z3618,Z3618⟩⟩,⟨⟨Z885,(R (R Z5246 u63 63) u127 127),Z885,Z885⟩,⟨Z1848,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6805,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3830,(R Z7741 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4923,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1199,(R Z5398 u90 90),Z1199,Z1199⟩,⟨(R u121 Z2119 121),(R Z6220 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7017,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5032 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1498,(R Z5538 u117 117),Z1498,Z1498⟩,⟨(R u126 Z2390 126),Z6492,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z7211 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z702,(R (R Z5144 u84 84) u117 117),Z702,Z702⟩,⟨Z1743,(R Z5683 u117 117),Z1743,Z1743⟩,⟨Z2632,Z6716,Z2632,Z2632⟩,⟨Z3663,(R Z7529 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z973,Z5275,Z973,Z973⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨(R u56 Z2884 56),Z6837,(R u56 Z2884 56),(R u56 Z2884 56)⟩,⟨Z3874,(R Z7768 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4251 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1054,(R Z5325 u90 90),Z1054,Z1054⟩,⟨(R Z1945 u46 46),Z6044,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2944 57),(R Z6880 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4955,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1312 u28 28),Z5446,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6300,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3318,(R Z7072 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z603,(R (R (R Z5072 u63 63) u84 84) u127 127),Z603,Z603⟩,⟨Z1606,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6551 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3534,(R Z7303 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u107 Z1793 107),Z5733,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2665,Z6749,Z2665,Z2665⟩,⟨Z3739,Z7605,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4539 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5345 u90 90),Z1114,Z1114⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6898,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4978 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R Z5484 u117 117),Z1381,Z1381⟩,⟨Z2256,(R Z6364 u28 28),Z2256,Z2256⟩,⟨Z3373,(R Z7108 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z650 u69 69),(R Z5094 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1651,(R Z5613 u117 117),Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z6612,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7422,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5221 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1830,(R Z5779 u117 117),Z1830,Z1830⟩,⟨(R u114 Z2706 114),Z6782,(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3801,(R Z7692 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4907 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5371 u90 90),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u56 Z2047 56),Z6168,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6942 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z447,Z5005,Z447,Z447⟩,⟨Z1458,(R Z5517 u117 117),Z1458,Z1458⟩,⟨Z2336,Z6444,Z2336,Z2336⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩,⟨⟨Z683,(R Z5120 u84 84),Z683,Z683⟩,⟨(R u65 Z1700 65),Z5656,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6676 u108 108),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5253,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1856,Z1856⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6810,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3835,(R Z7746 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5413 u90 90) u117 117),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z6236,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),Z7040,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5038 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1536 126),Z5544,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3498,Z7227,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z5150 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1750 114),(R Z5689 u117 117),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2645,Z6731,Z2645,Z2645⟩,⟨Z3672,Z7566,Z3672,Z3672⟩⟩,⟨⟨Z980,(R Z5288 u117 117),Z980,Z980⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R u56 Z2891 56),(R Z6841 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3878,(R Z7813 u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4367 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5329 u90 90),Z1077,Z1077⟩,⟨Z1951,Z6060,Z1951,Z1951⟩,⟨(R u57 Z2948 57),Z6886,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4961,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1358,(R (R Z5453 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2232 107),Z6316,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,Z7080,Z3323,Z3323⟩⟩,⟨⟨Z615,(R (R Z5076 u84 84) u90 90),Z615,Z615⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5590,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z6568 u28 28),Z2484,Z2484⟩,⟨Z3550,(R Z7357 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z800,(R Z5197 u90 90),Z800,Z800⟩,⟨Z1818,(R Z5743 u117 117),Z1818,Z1818⟩,⟨(R u56 Z2673 56),Z6753,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3756,(R Z7623 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4645 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R Z5352 u90 90),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6120,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4984,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨(R u12 Z2260 12),Z6384,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3384,Z7126,Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z5100 u84 84),Z654,Z654⟩,⟨Z1658,(R Z5628 u117 117),Z1658,Z1658⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6632,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3609,(R Z7451 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),Z5227,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,(R (R Z5788 u63 63) u127 127),Z1835,Z1835⟩,⟨Z2731,(R Z6789 u108 108),Z2731,Z2731⟩,⟨Z3808,(R Z7696 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4911 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5378 u90 90) u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6184,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6978 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z458,(R (R Z5011 u63 63) u127 127),Z458,Z458⟩,⟨(R Z1470 u30 30),Z5524,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨Z3447,Z7172,Z3447,Z3447⟩⟩,⟨⟨Z689,(R Z5127 u84 84),Z689,Z689⟩,⟨Z1712,(R (R Z5662 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R u114 Z2612 114) u122 122),Z6688,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3645,Z7500,Z3645,Z3645⟩⟩,⟨⟨(R Z940 u23 23),Z5258,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1865 u108 108),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2818 126),Z6816,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,(R Z7753 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z268,(R Z4939 u90 90),Z268,Z268⟩,⟨(R u57 Z1244 57),Z5419,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6252,Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z7044,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5050 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1547 u90 90),(R (R Z5550 u63 63) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2425 u63 63),Z6515,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,(R Z7252 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1755 114),(R (R Z5701 u63 63) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2651,Z6735,Z2651,Z2651⟩,⟨Z3689,(R Z7584 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z989,(R (R Z5297 u63 63) u127 127),Z989,Z989⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5996,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6847 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R Z4105 u117 117),(R Z7838 u108 108),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4391,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R Z5335 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1956,Z6081,Z1956,Z1956⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4966,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1365 u28 28),Z5462,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6336 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩,⟨⟨Z625,(R (R Z5081 u84 84) u90 90),Z625,Z625⟩,⟨Z1640,Z5596,Z1640,Z1640⟩,⟨Z2500,Z6584,Z2500,Z2500⟩,⟨Z3568,Z7390,Z3568,Z3568⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5206 u90 90),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1822,(R (R Z5752 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u56 Z2683 56),(R Z6760 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3762,(R Z7639 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4707 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R Z5358 u90 90),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z6132 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6920,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4991,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1427,Z1427⟩,⟨Z2308,(R Z6412 u28 28),Z2308,Z2308⟩,⟨Z3390,(R Z7135 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5107 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1669 1),Z5636,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u114 Z2589 114),Z6648,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3614,Z7463,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),Z5235,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1839,(R (R Z5822 u63 63) u127 127),Z1839,Z1839⟩,⟨Z2741,Z6795,Z2741,Z2741⟩,⟨Z3826,(R Z7729 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4919 u84 84),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1193,(R Z5392 u90 90),Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6200,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3124,(R Z6995 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5017 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1490,(R (R Z5531 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z6476,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,(R Z7198 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z5136 u84 84),Z695,Z695⟩,⟨(R Z1736 u50 50),(R Z5668 u117 117),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2620,Z6708,Z2620,Z2620⟩,⟨Z3653,(R Z7518 u108 108),Z3653,Z3653⟩⟩,⟨⟨Z958,Z5266,Z958,Z958⟩,⟨(R Z1870 u108 108),Z5930,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2837,(R Z6825 u108 108),Z2837,Z2837⟩,⟨Z3864,(R Z7761 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z290,(R Z4945 u90 90),Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z5427 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2161 u46 46),Z6268,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3208 126),Z7052,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5058 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1574 u23 23),Z5564,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6524,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3517,(R Z7261 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,Z5712,Z1760,Z1760⟩,⟨Z2657,Z6739,Z2657,Z2657⟩,⟨Z3710,(R Z7590 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z996 u28 28),(R (R Z5312 u63 63) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1924,Z6012,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z6858,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4125 u84 84) u90 90),Z7848,(R (R Z4125 u84 84) u90 90),(R (R Z4125 u84 84) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4191 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u23 23),(R Z5320 u90 90),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1934,Z6032,Z1934,Z1934⟩,⟨(R u57 Z2941 57),(R Z6874 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4952,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1296,(R (R Z5442 u63 63) u127 127),Z1296,Z1296⟩,⟨(R (R Z2185 u108 108) u122 122),Z6288,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3306 126),Z7068,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5068 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u87 Z1584 87),(R (R Z5571 u63 63) u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2472,(R Z6544 u28 28),Z2472,Z2472⟩,⟨Z3528,Z7293,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5183 u84 84) u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1789 u43 43),(R Z5728 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2662,Z6746,Z2662,Z2662⟩,⟨Z3735,(R Z7595 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4465 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5341 u90 90),Z1108,Z1108⟩,⟨Z1968,Z6095,Z1968,Z1968⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4972,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1373,Z5471,Z1373,Z1373⟩,⟨Z2253,Z6356,Z2253,Z2253⟩,⟨Z3353,Z7105,Z3353,Z3353⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5090 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1646,(R (R Z5607 u63 63) u127 127),Z1646,Z1646⟩,⟨(R Z2505 u108 108),Z6604,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3579,(R Z7413 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z825 1),Z5215,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1827,(R Z5770 u117 117),Z1827,Z1827⟩,⟨(R u114 Z2694 114),(R Z6775 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3787,(R Z7683 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4904 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5366 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2041,(R Z6155 u108 108),Z2041,Z2041⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4998 u117 117),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5513,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2319 u46 46),Z6432,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3433,(R Z7154 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z680,(R (R (R Z5114 u63 63) u84 84) u127 127),Z680,Z680⟩,⟨(R u65 Z1694 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2599 114),Z6669,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3619,(R Z7485 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z887 u50 50),Z5247,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1850,(R (R Z5837 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u62 Z2780 62),Z6807,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3831,(R Z7742 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4925,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1200 56),(R Z5401 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6224,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7032 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z493,Z5034,Z493,Z493⟩,⟨Z1499,Z5540,Z1499,Z1499⟩,⟨(R u126 Z2391 126),(R Z6493 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z703,(R Z5146 u84 84),Z703,Z703⟩,⟨(R u114 Z1744 114),Z5685,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2635,Z6717,Z2635,Z2635⟩,⟨Z3665,(R Z7530 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z974,(R (R Z5276 u63 63) u127 127),Z974,Z974⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R u56 Z2885 56),Z6838,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3875,Z7798,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z1060 87),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R Z1948 u46 46),Z6048,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2945 57),Z6883,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4956,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5447,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z6304,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,Z7073,Z3319,Z3319⟩⟩,⟨⟨Z605,(R (R Z5073 u84 84) u90 90),Z605,Z605⟩,⟨Z1614,(R (R Z5586 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2479 u64 64),(R Z6552 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,(R Z7322 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u107 Z1799 107),(R Z5734 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2666,Z6750,Z2666,Z2666⟩,⟨Z3741,Z7607,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4551 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R Z5347 u90 90),Z1115,Z1115⟩,⟨Z1976,Z6111,Z1976,Z1976⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6899,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4979,Z387,Z387⟩,⟨Z1384,(R (R Z5487 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u12 Z2257 12),Z6368,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3375,(R Z7114 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5095 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1654,Z5615,Z1654,Z1654⟩,⟨(R u57 Z2522 57),(R Z6616 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3594,(R Z7434 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),Z5222,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,(R (R Z5782 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6783 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3803,(R (R Z7693 u28 28) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2052,Z6172,Z2052,Z2052⟩,⟨(R (R Z3097 u28 28) u64 64),Z6954,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z5007,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1459,Z5519,Z1459,Z1459⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,⟨Z3443,(R Z7163 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z684,(R (R Z5123 u84 84) u117 117),Z684,Z684⟩,⟨(R u65 Z1701 65),Z5658,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6680,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3635,Z7496,Z3635,Z3635⟩⟩,⟨⟨Z917,(R Z5254 u117 117),Z917,Z917⟩,⟨Z1857,(R (R Z5852 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u62 Z2792 62),Z6811,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R Z7749 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,Z4935,Z247,Z247⟩,⟨Z1235,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6240,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),Z7041,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),Z5040,(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u126 Z1541 126),Z5546,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,Z6504,Z2403,Z2403⟩,⟨Z3500,(R Z7234 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z5152 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1752 114),Z5691,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2647,Z6732,Z2647,Z2647⟩,⟨Z3674,(R Z7568 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z982,(R (R Z5291 u63 63) u127 127),Z982,Z982⟩,⟨Z1902,Z5984,Z1902,Z1902⟩,⟨(R u56 Z2894 56),(R Z6843 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,⟨Z3879,Z7817,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4369,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5330 u90 90),Z1079,Z1079⟩,⟨Z1952,Z6068,Z1952,Z1952⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4962 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,Z5454,Z1359,Z1359⟩,⟨(R u107 Z2233 107),Z6324,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,Z7081,Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R Z5077 u84 84) u90 90),Z620,Z620⟩,⟨Z1637,Z5591,Z1637,Z1637⟩,⟨Z2489,Z6572,Z2489,Z2489⟩,⟨Z3563,(R (R Z7358 u28 28) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5198 u90 90),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1819,(R (R Z5746 u63 63) u127 127),Z1819,Z1819⟩,⟨Z2674,(R Z6754 u28 28),Z2674,Z2674⟩,⟨Z3757,(R Z7628 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4647 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R Z5353 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6124,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),Z6906,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4987 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5493 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u12 Z2261 12),Z6400,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,(R Z7128 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z657,(R (R (R Z5101 u63 63) u84 84) u127 127),Z657,Z657⟩,⟨Z1659,Z5630,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6636,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7452 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R Z5231 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z5818,Z1836,Z1836⟩,⟨Z2732,Z6791,Z2732,Z2732⟩,⟨Z3809,Z7703,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4914 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5380 u90 90),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6188,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z3119 u122 122),(R Z6988 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z459,Z5013,Z459,Z459⟩,⟨(R Z1472 u30 30),Z5525,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,Z6464,Z2346,Z2346⟩,⟨Z3449,(R Z7184 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z690,(R Z5128 u84 84),Z690,Z690⟩,⟨Z1723,Z5664,Z1723,Z1723⟩,⟨Z2613,(R Z6696 u108 108),Z2613,Z2613⟩,⟨Z3647,(R Z7508 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R Z942 u23 23),Z5260,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1866 u108 108),Z5878,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2825,Z6817,Z2825,Z2825⟩,⟨Z3861,(R Z7754 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z269,(R Z4940 u90 90),Z269,Z269⟩,⟨(R u57 Z1245 57),Z5421,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2157 u46 46),(R Z6256 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3202 126),Z7047,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,Z5559,Z1553,Z1553⟩,⟨(R (R Z2426 u43 43) u63 63),Z6516,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3506,(R (R Z7253 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R Z5165 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5703 u117 117),Z1756,Z1756⟩,⟨Z2652,Z6736,Z2652,Z2652⟩,⟨Z3690,Z7586,Z3690,Z3690⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z5306 u63 63) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6000,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6852 u108 108),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,⟨(R Z4107 u117 117),Z7842,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4417 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1100 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1957,Z6083,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4967,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1368,(R (R Z5463 u63 63) u127 127),Z1368,Z1368⟩,⟨(R (R u107 Z2238 107) u108 108),Z6340,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3337,(R Z7085 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z631,(R (R Z5083 u84 84) u90 90),Z631,Z631⟩,⟨Z1641,(R (R Z5597 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2501 u108 108),(R Z6588 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3569,Z7391,Z3569,Z3569⟩⟩,⟨⟨Z811,(R (R (R Z5207 u63 63) u90 90) u127 127),Z811,Z811⟩,⟨Z1823,Z5761,Z1823,Z1823⟩,⟨(R u56 Z2684 56),Z6762,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3763,(R (R Z7648 u28 28) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,(R (R Z5359 u90 90) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z6136,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6921,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4992,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5508 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3422,(R Z7136 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5108 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2590 114),Z6652,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3615,(R Z7470 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z859,Z5239,Z859,Z859⟩,⟨Z1844,(R Z5828 u117 117),Z1844,Z1844⟩,⟨Z2743,(R Z6796 u28 28),Z2743,Z2743⟩,⟨Z3827,Z7732,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1194,(R (R Z5393 u90 90) u117 117),Z1194,Z1194⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6208,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6996 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5019,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1495,Z5534,Z1495,Z1495⟩,⟨(R u126 Z2384 126),(R Z6480 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3456,Z7200,Z3456,Z3456⟩⟩,⟨⟨Z699,(R (R (R Z5137 u63 63) u84 84) u127 127),Z699,Z699⟩,⟨(R Z1738 u50 50),Z5670,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2623,Z6712,Z2623,Z2623⟩,⟨Z3654,Z7520,Z3654,Z3654⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5267 u63 63) u127 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,Z5942,Z1871,Z1871⟩,⟨(R (R Z2851 u23 23) u63 63),(R Z6829 u28 28),(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩,⟨Z3866,(R (R Z7764 u28 28) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z291,(R Z4947 u90 90),Z291,Z291⟩,⟨(R u121 Z1277 121),Z5429,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2162 u46 46),Z6272,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3209 126),Z7054,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5059 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1577 u23 23) u63 63),(R (R Z5565 u63 63) u127 127),(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨Z2454,Z6528,Z2454,Z2454⟩,⟨Z3519,(R Z7279 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z758,(R Z5173 u84 84),Z758,Z758⟩,⟨Z1765,(R Z5713 u117 117),Z1765,Z1765⟩,⟨Z2658,Z6740,Z2658,Z2658⟩,⟨Z3712,(R Z7591 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z1023,(R Z5315 u90 90),Z1023,Z1023⟩,⟨Z1925,(R Z6016 u108 108),Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R Z6859 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7851 u108 108),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38113 ok38113)
