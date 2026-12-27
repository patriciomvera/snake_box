import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959450) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 9150485875051465343020) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728659) (lf 1103490771497566246) (lf 1728659) (lf 1728659)) (node (lf 3162431) (lf 127553415872534) (lf 3162431) (lf 3162431))) (node (node (lf 352267) (lf 837769590141796376) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 128649974775860) (lf 1433647) (lf 1433647)) (node (lf 128108474425509) (lf 6051252706886319079432) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408241) (lf 792723700276658212) (lf 3408241) (lf 3408241))) (node (node (lf 14161191059) (lf 900805692213329948) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 9150620990736868098106) (lf 12685107373) (lf 12685107373)) (node (lf 811059) (lf 1044916486805815308) (lf 811059) (lf 811059)) (node (lf 1116978478555529244) (lf 1044949476047454278) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 1279038238836817932) (lf 100062001020968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128106595147913) (lf 1117019159478976602) (lf 128106595147913) (lf 128106595147913)) (node (lf 3326223) (lf 828750302298767380) (lf 3326223) (lf 3326223)) (lf 136348502523956))) (node (node (node (lf 1204359) (lf 1053968763756265483) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1035922479141093420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14094483606) (lf 134704133701700) (lf 14094483606) (lf 14094483606)) (node (lf 3408201) (lf 7674584209669826576410) (lf 3408201) (lf 3408201))) (node (node (lf 112711552868493) (lf 1116994970222805016) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 8412616117599299239990) (lf 11879702701) (lf 11879702701)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831)) (node (lf 3539321) (lf 891813892429758502) (lf 3539321) (lf 3539321))) (node (node (lf 117108525670547) (lf 7822257242551085383708) (lf 117108525670547) (lf 117108525670547)) (node (lf 12617973936) (lf 1026930672914874440) (lf 12617973936) (lf 12617973936)) (node (lf 2007269) (lf 693631314334793740) (lf 2007269) (lf 2007269)) (lf 116557561364520)) (node (node (lf 8117414155484147122316) (lf 112156226453544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112163810721930) (lf 1103478674856214536) (lf 112163810721930) (lf 112163810721930)) (node (lf 3244315) (lf 6494001592850987663380) (lf 3244315) (lf 3244315)) (lf 1116992772475125814))) (node (node (node (lf 2483134469) (lf 102258474024984) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 954865381221548084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 190221619118106) (lf 6493884492663606050824) (lf 190221619118106) (lf 190221619118106)) (node (lf 3539285) (lf 738678304382681120) (lf 3539285) (lf 3539285))) (node (node (lf 1433745) (lf 1035944469373550616) (lf 1433745) (lf 1433745)) (node (lf 11363716796102272647188) (lf 1116992771199811638) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1925227) (lf 101164197117960) (lf 1925227) (lf 1925227)) (node (lf 9328459800) (lf 1044931881982099498) (lf 9328459800) (lf 9328459800))) (node (node (lf 18143619768341) (lf 1026906483659063324) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505183301) (lf 8634031101774372962380) (lf 55530505183301) (lf 55530505183301)) (node (lf 2007229) (lf 747674509863337996) (lf 2007229) (lf 2007229)) (lf 954857688331354156)) (node (node (lf 1335331) (lf 126450683084840) (lf 1335331) (lf 1335331)) (node (lf 121510062301325) (lf 134705744805900) (lf 121510062301325) (lf 121510062301325)) (node (lf 3309863) (lf 909808493555908628) (lf 3309863) (lf 3309863)) (lf 109960223260744))) (node (node (node (lf 1237127) (lf 94564040146968) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458380) (lf 1035940071326974004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15504023779) (lf 7453151213295266594824) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 127554086961184) (lf 3391845) (lf 3391845))) (node (node (lf 11879456909) (lf 774704900767809564) (lf 11879456909) (lf 11879456909)) (node (lf 100617260679318) (lf 918836584605384762) (lf 100617260679318) (lf 100617260679318)) (node (lf 1067481769849749676) (lf 1044949471886704648) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 125353654517784) (lf 936857586492899398) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 50031738724379) (lf 100059182432296) (lf 50031738724379) (lf 50031738724379)) (node (lf 15503777987) (lf 1117009263874228308) (lf 15503777987) (lf 15503777987)) (node (lf 3211529) (lf 6051207677487115059220) (lf 3211529) (lf 3211529)) (lf 116553870114827)) (node (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 6510223433) (lf 134700912541728) (lf 6510223433) (lf 6510223433)) (node (lf 3522861) (lf 828753600967917590) (lf 3522861) (lf 3522861)) (lf 1035944471588290644)))) (node (node (node (node (lf 155659) (lf 126452897726560) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 8412634126500250615852) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308436063486623764) (lf 1103478677137915946) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3350935) (lf 720660607338283034) (lf 3350935) (lf 3350935))) (node (node (lf 1400971) (lf 100061598367768) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1117018059967332404) (lf 3154468903) (lf 3154468903)) (node (lf 1099005867797004452) (lf 720650711733633032) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3506545) (lf 936838887815807012) (lf 3506545) (lf 3506545))) (node (node (lf 12013756563) (lf 1026906483658752028) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 918844281589432392) (lf 12684992669) (lf 12684992669)) (node (lf 2007251) (lf 6493929530858903093260) (lf 2007251) (lf 2007251)) (lf 94560953106443)) (node (node (lf 121506840682651) (lf 954865381221548072) (lf 121506840682651) (lf 121506840682651)) (node (lf 127556839325832) (lf 1117018059967332448) (lf 127556839325832) (lf 127556839325832)) (node (lf 3277077) (lf 7453205263087864905748) (lf 3277077) (lf 3277077)) (lf 900819990092513334))) (node (node (node (lf 1335435) (lf 774704900767711256) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 9150620983040286703660) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526426865737) (lf 134705745281094) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440973) (lf 7674593216869081333786) (lf 3440973) (lf 3440973))) (node (node (lf 6346382602072256233604) (lf 109957605818392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 918834385582129206) (lf 3691421747) (lf 3691421747)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391869) (lf 127555698212902) (lf 3391869) (lf 3391869))) (node (node (lf 116558702747794) (lf 900805693421453340) (lf 116558702747794) (lf 116558702747794)) (node (lf 103366442483872) (lf 1026930672914923592) (lf 103366442483872) (lf 103366442483872)) (node (lf 7986798647) (lf 720652910756888588) (lf 7986798647) (lf 7986798647)) (lf 125353386082344)) (node (node (lf 4228128799) (lf 1053954470104891432) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 1103490769484300296) (lf 1679437) (lf 1679437)) (node (lf 3490077) (lf 7305658332095684329492) (lf 3490077) (lf 3490077)) (lf 102263641866298))) (node (node (node (lf 9463472261) (lf 6040125464) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 918844280247222324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832803997) (lf 630578720528236552) (lf 14832803997) (lf 14832803997)) (node (lf 3391835) (lf 6494001599448057430048) (lf 3391835) (lf 3391835))) (node (node (lf 1187857) (lf 125351037190168) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1116992771199860790) (lf 34638307581975) (lf 34638307581975)) (node (lf 1630361895557480490) (lf 127555697967112) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 100064618266648) (lf 127555698245674) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 48930482233367) (lf 9150620974244193681436) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926090784102505085681668) (lf 1117004865827717196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134156258083004) (lf 1044928581433901068) (lf 134156258083004) (lf 134156258083004)) (lf 1035922479140667403)) (node (node (lf 2886000675) (lf 1117019159478976552) (lf 2886000675) (lf 2886000675)) (node (lf 1062963875027697804) (lf 1103490770289606676) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3457321) (lf 891794095985967124) (lf 3457321) (lf 3457321)) (lf 1035937874518523976))) (node (node (node (lf 40134926082057) (lf 1116987273641295896) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 116554675683380) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772475619) (lf 6051207670890045292552) (lf 15772475619) (lf 15772475619)) (node (lf 3539301) (lf 747687702258040868) (lf 3539301) (lf 3539301))) (node (node (lf 14026940553) (lf 918820090991149084) (lf 14026940553) (lf 14026940553)) (node (lf 34638576115755) (lf 954865382027067450) (lf 34638576115755) (lf 34638576115755)) (node (lf 15705358510) (lf 5903624713299868942348) (lf 15705358510) (lf 15705358510)) (node (lf 136347495104523) (lf 127557308973136) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 85232590957989897410068490) (lf 116553870114856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 1117009263874277460) (lf 48933166964805) (lf 48933166964805)) (node (lf 3326217) (lf 828744804740546580) (lf 3326217) (lf 3326217)) (lf 9328869428)) (node (node (lf 55528894275619) (lf 819749696221659180) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027423944) (lf 134702523777060) (lf 14027423944) (lf 14027423944)) (node (lf 3309873) (lf 828755799991205910) (lf 3309873) (lf 3309873)) (lf 1117009264881107028)))) (node (node (node (node (lf 548883) (lf 128652189450336) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 8412670155297269645356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 134155184283858) (lf 1103490772168654896) (lf 134155184283858) (lf 134155184283858)) (node (lf 3227973) (lf 720660608680460314) (lf 3227973) (lf 3227973))) (node (node (lf 42334217707533) (lf 900822184887795736) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702695) (lf 7379535399074901999670) (lf 11879702695) (lf 11879702695)) (node (lf 1612353544697692230) (lf 6125057697579801018376) (lf 1612353544697692230) (lf 1612353544697692230)) (node (lf 3473779) (lf 127554355396644) (lf 3473779) (lf 3473779))) (node (node (lf 29139004497941) (lf 7379517370382741323804) (lf 29139004497941) (lf 29139004497941)) (node (lf 1432179320012849198) (lf 9150503904843137646664) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1728691) (lf 6051225687487578062860) (lf 1728691) (lf 1728691)) (lf 9328558120)) (node (node (lf 121506840682645) (lf 918844280247222312) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081294923) (lf 9150639029324633423974) (lf 50033081294923) (lf 50033081294923)) (node (lf 3227927) (lf 6272631656766815633428) (lf 3227927) (lf 3227927)) (lf 100064886997046))) (node (node (node (lf 1597603) (lf 900805692213133336) (lf 1597603) (lf 1597603)) (node (lf 1333091880732491784) (lf 954863182198259764) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 53332287234073) (lf 134705745363024) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178833) (lf 936849887898239002) (lf 3178833) (lf 3178833))) (node (node (lf 7527046286980775231620) (lf 1117002666804314136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550856883) (lf 954863182601158710) (lf 12550856883) (lf 12550856883)) (node (lf 128108608659657) (lf 747672310840082440) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506557) (lf 91265371242534) (lf 3506557) (lf 3506557))) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 1693419988264583256) (lf 720652912099065868) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136348502523944)) (node (node (lf 1318945) (lf 1026937269984591912) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 666609718516678668) (lf 44535388872717) (lf 44535388872717)) (node (lf 3244321) (lf 792714902841458708) (lf 3244321) (lf 3244321)) (lf 1053944574500093963))) (node (node (node (lf 11074117765) (lf 128649974317080) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1026930672914726964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 193520556769360) (lf 6051198663690790535176) (lf 193520556769360) (lf 193520556769360)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 126450683084824) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 9150639002936354357302) (lf 101717107957927) (lf 101717107957927)) (node (lf 15772246187) (lf 936823494653018120) (lf 15772246187) (lf 15772246187)) (node (lf 109960491499544) (lf 936845485422542896) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 48929945329673) (lf 837764092583575592) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 1117004865827766348) (lf 1630279) (lf 1630279)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619)) (lf 100064886702132)) (node (node (lf 12013838499) (lf 918828887084269612) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 1103472078725873686) (lf 5436465227) (lf 5436465227)) (node (lf 3244331) (lf 6051225692985136201750) (lf 3244331) (lf 3244331)) (lf 1053954470104891403))) (node (node (node (lf 79791760605869319544422404) (lf 112155286732824) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915460010125) (lf 1117009263874179124) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772442787) (lf 828744803935240200) (lf 15772442787) (lf 15772442787)) (node (lf 3457383) (lf 828755800930730020) (lf 3457383) (lf 3457383))) (node (node (lf 7674638256168252833928) (lf 1026906483658653724) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414162721943142426) (lf 1035930175722438714) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 24696717360) (lf 6493920523659648335884) (lf 24696717360) (lf 24696717360)) (node (lf 85771235524636) (lf 15569977406) (lf 85771235524636) (lf 85771235524636))) (node (node (lf 837755303000948874) (lf 126450682724392) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 48933166964745) (lf 9150621005030519259220) (lf 48933166964745) (lf 48933166964745)) (node (lf 3260685) (lf 6125012668180596998164) (lf 3260685) (lf 3260685)) (lf 125353386082356)) (node (node (lf 55528894341157) (lf 7379535393577343860780) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 134701180977188) (lf 1728595) (lf 1728595)) (node (lf 3473717) (lf 792716003695263766) (lf 3473717) (lf 3473717)) (lf 9328918618)))) (node (node (node (node (lf 1138821) (lf 1035953265466703883) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 94564443177004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728711) (lf 16443572408) (lf 1728711) (lf 1728711)) (node (lf 3227975) (lf 828752501724708890) (lf 3227975) (lf 3227975))) (node (node (lf 81000833945388945089052676) (lf 102261024309272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433767) (lf 7527172402059630149686) (lf 1433767) (lf 1433767)) (node (lf 15638257891) (lf 738665109840494600) (lf 15638257891) (lf 15638257891)) (node (lf 3424633) (lf 792724799788285990) (lf 3424633) (lf 3424633))) (node (node (lf 46732801187861) (lf 8412535038512355262492) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685090993) (lf 8486457146985404858440) (lf 12685090993) (lf 12685090993)) (node (lf 958565) (lf 693631312992616460) (lf 958565) (lf 958565)) (lf 112155286634507)) (node (node (lf 6936696433977169445004) (lf 1026930672914726952) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979607107) (lf 1103469878763061256) (lf 58829979607107) (lf 58829979607107)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153)) (lf 1026920779927552054))) (node (node (node (lf 1409359877) (lf 1116978477548142616) (lf 1409359877) (lf 1409359877)) (node (lf 58826892337187) (lf 1053942375476805684) (lf 58826892337187) (lf 58826892337187)) (node (lf 12691900403601361141784) (lf 5903588682303826657288) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3391829) (lf 127553684307994) (lf 3391829) (lf 3391829))) (node (node (lf 647215) (lf 1053954470104891416) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 8634031089679745056822) (lf 12550824083) (lf 12550824083)) (node (lf 128108541542600) (lf 828759097586614280) (lf 128108541542600) (lf 128108541542600)) (node (lf 136348770959367) (lf 127554489614374) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 10256632915856673923078) (lf 8412670146501176623132) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15235375299) (lf 9150639012831959007304) (lf 15235375299) (lf 15235375299)) (node (lf 136905574121656) (lf 7674584201973245181964) (lf 136905574121656) (lf 136905574121656)) (lf 819749699509993516)) (node (node (lf 10625756950164884652048) (lf 6443188264) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 121510062301387) (lf 1103478675124649996) (lf 121510062301387) (lf 121510062301387)) (node (lf 3162407) (lf 936849887495585812) (lf 3162407) (lf 3162407)) (lf 1116994971498381370))) (node (node (node (lf 188423) (lf 837764092583575576) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 954875276826345524) (lf 24741897609229) (lf 24741897609229)) (node (lf 1859683) (lf 828743704423596040) (lf 1859683) (lf 1859683)) (node (lf 3490145) (lf 7674638256163890004000) (lf 3490145) (lf 3490145))) (node (node (lf 3288604689) (lf 1053967664244621336) (lf 3288604689) (lf 3288604689)) (node (lf 101167352135846) (lf 8412616119798322495546) (lf 101167352135846) (lf 101167352135846)) (node (lf 15906726061) (lf 891787498916200456) (lf 15906726061) (lf 15906726061)) (node (lf 9060433944) (lf 108863999754308) (lf 9060433944) (lf 9060433944))) (node (node (lf 10330573015638421438472) (lf 94564442800168) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12027736542807803314182) (lf 9150621000632472748108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 3416479) (lf 909804096448970764) (lf 3416479) (lf 3416479)) (lf 112155286732811)) (node (node (lf 15235080355) (lf 1026915279751774252) (lf 15235080355) (lf 15235080355)) (node (lf 53331750412361) (lf 1103472079396962336) (lf 53331750412361) (lf 53331750412361)) (node (lf 3391789) (lf 6125057705276382412822) (lf 3391789) (lf 3391789)) (lf 116557293027412))) (node (node (node (lf 109960827576454) (lf 125351036878872) (lf 109960827576454) (lf 109960827576454)) (node (lf 8707655931444491223180) (lf 128649974726708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1603345245797105700) (lf 6051225685288554807304) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457387) (lf 828759099465662500) (lf 3457387) (lf 3457387))) (node (node (lf 1812127763) (lf 7822194192156302082076) (lf 1812127763) (lf 1812127763)) (node (lf 103366643761306) (lf 1035930175722487866) (lf 103366643761306) (lf 103366643761306)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947)) (node (lf 954848892238331932) (lf 114355115524164) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 18143888236557) (lf 900819985864507432) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852041) (lf 128649974775898) (lf 48933703852041) (lf 48933703852041)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535)) (lf 126450682724363)) (node (node (lf 125905692565637) (lf 7822320301741961707564) (lf 125905692565637) (lf 125905692565637)) (node (lf 1745107) (lf 101166210785318) (lf 1745107) (lf 1745107)) (node (lf 3424567) (lf 936831191234412566) (lf 3424567) (lf 3424567)) (lf 126453166162010))))) (node (node (node (node (node (lf 155653) (lf 125353386082400) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 7822338316140471222316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1744981) (lf 1103496269055787046) (lf 1744981) (lf 1744981)) (node (lf 3244351) (lf 6051252716781923729434) (lf 3244351) (lf 3244351))) (node (node (lf 614411) (lf 900819985864507416) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 136347495694388) (lf 3288719403) (lf 3288719403)) (node (lf 130307766132901) (lf 6125039683181291503624) (lf 130307766132901) (lf 130307766132901)) (node (lf 3441009) (lf 1044931881579446308) (lf 3441009) (lf 3441009))) (node (node (lf 10403111059) (lf 918820090991247388) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 9150639005135377612858) (lf 12685107357) (lf 12685107357)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987)) (node (lf 1116978477548142603) (lf 127556637098054) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 1279039888305586188) (lf 1026920777309929512) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 128107132035209) (lf 1117021358502264922) (lf 128107132035209) (lf 128107132035209)) (node (lf 3178773) (lf 720657308400746516) (lf 3178773) (lf 3178773)) (lf 136347495333899))) (node (node (node (lf 1335431) (lf 1117019160754192486) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 1053936877919010860) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287332425) (lf 16442392644) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162443) (lf 738675007189975066) (lf 3162443) (lf 3162443))) (node (node (lf 95118293049477) (lf 918844280247222296) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 8633977046484216512566) (lf 11879686289) (lf 11879686289)) (node (lf 128108608413863) (lf 738665111585325064) (lf 128108608413863) (lf 128108608413863)) (node (lf 3187075) (lf 909828290939273254) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 837755298638151708) (lf 117108525670533) (lf 117108525670533)) (node (lf 12617973920) (lf 1035937872303833160) (lf 12617973920) (lf 12617973920)) (node (lf 2007253) (lf 6051252709085342334988) (lf 2007253) (lf 2007253)) (lf 9060433960)) (node (node (lf 8117414157133615890572) (lf 112156629106728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128656552321162) (lf 134702523547656) (lf 128656552321162) (lf 128656552321162)) (node (lf 3277083) (lf 828753600833699860) (lf 3277083) (lf 3277083)) (lf 918836587893719098))) (node (node (node (lf 4630618117) (lf 109955994943512) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 102261024309300) (lf 102816082665643) (lf 102816082665643)) (node (lf 1558295504352788506) (lf 630578719186059272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178841) (lf 7453223284083444187168) (lf 3178841) (lf 3178841))) (node (node (lf 1433739) (lf 1053958868151468056) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 1026920777310273590) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 199018786078794) (lf 891813890416492552) (lf 199018786078794) (lf 199018786078794)) (node (lf 94567328481304) (lf 909828291207708714) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 13745439023113) (lf 1116978477548650524) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336097181701) (lf 9150539935839179931724) (lf 42336097181701) (lf 42336097181701)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725)) (lf 94567328858156)) (node (node (lf 2617548835) (lf 128649974775848) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323533) (lf 1103472078591655956) (lf 130306155323533) (lf 130306155323533)) (node (lf 3326247) (lf 936830091722784788) (lf 3326247) (lf 3326247)) (lf 1026930672914726919))) (node (node (node (lf 1368199) (lf 94564442800152) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 1053954470104891444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15772459235) (lf 7674512142180183867400) (lf 15772459235) (lf 15772459235)) (node (lf 3424613) (lf 6272640672762163413028) (lf 3424613) (lf 3424613))) (node (node (lf 14026940557) (lf 85765396955164) (lf 14026940557) (lf 14026940557)) (node (lf 16711622839) (lf 918836585008037946) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 127552476348424) (lf 1925351) (lf 1925351)) (node (lf 126452897726488) (lf 936859785516154954) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 50031738740763) (lf 102258474123304) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035937878814244998) (lf 1026937269984690260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3227913) (lf 6124994653782087483412) (lf 3227913) (lf 3227913)) (lf 116557561364532)) (node (node (lf 29139809902627) (lf 7379517379178834346028) (lf 29139809902627) (lf 29139809902627)) (node (lf 6510223377) (lf 134705744969760) (lf 6510223377) (lf 6510223377)) (node (lf 3178801) (lf 7674593214670058078230) (lf 3178801) (lf 3178801)) (lf 1035944469373550603)))) (node (node (node (node (lf 286731) (lf 126450683084811) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 9150503889449974857772) (lf 56628540137507) (lf 56628540137507)) (node (lf 102762974708232082422267924) (lf 134705745051690) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3547567) (lf 7305631313796454940698) (lf 3547567) (lf 3547567))) (node (node (lf 1663115) (lf 100062001020952) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1053968763756265524) (lf 4228243499) (lf 4228243499)) (node (lf 1099008066820260004) (lf 7453205256490795139080) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359091) (lf 90165859614756) (lf 3359091) (lf 3359091))) (node (node (lf 14161240211) (lf 1035913683047710748) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 8412634141893413404744) (lf 34638576148527) (lf 34638576148527)) (node (lf 2007219) (lf 675616914483101708) (lf 2007219) (lf 2007219)) (lf 94567328481320)) (node (node (lf 86322065875085) (lf 102260621656104) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044949476249747592) (lf 1117019159478976608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3326229) (lf 7674566191972782178324) (lf 3326229) (lf 3326229)) (lf 954863185621057590))) (node (node (node (lf 1597579) (lf 85765396856856) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508196) (lf 9150638997438796218412) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933972287513) (lf 134705745313866) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457357) (lf 747682206444732442) (lf 3457357) (lf 3457357))) (node (node (lf 7526974222789667537028) (lf 1026930672914726936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 918834385984782390) (lf 3959857203) (lf 3959857203)) (node (lf 15503777959) (lf 747672309497905160) (lf 15503777959) (lf 15503777959)) (node (lf 3416479) (lf 91265371193382) (lf 3416479) (lf 3416479))) (node (node (lf 116558232961156) (lf 900805693824106524) (lf 116558232961156) (lf 116558232961156)) (node (lf 4765294659) (lf 1035937872303882312) (lf 4765294659) (lf 4765294659)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929)) (lf 125353654517800)) (node (node (lf 2080595991) (lf 1117004865827602472) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 1103496267042521096) (lf 44535388921925) (lf 44535388921925)) (node (lf 3522845) (lf 7674593213570546450452) (lf 3522845) (lf 3522845)) (lf 102263910301754))) (node (node (node (lf 10000343173) (lf 6442778648) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 954873077803057204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832738461) (lf 5534689829625983565832) (lf 14832738461) (lf 14832738461)) (node (lf 3440987) (lf 828753601639006240) (lf 3440987) (lf 3440987))) (node (node (lf 1140957193) (lf 126450683035672) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 8486529194683838267446) (lf 65425170161703) (lf 65425170161703)) (node (lf 15906726059) (lf 74772696776712) (lf 15906726059) (lf 15906726059)) (node (lf 100064886702104) (lf 7674755355251759988778) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 48929945346057) (lf 9150638988642703196188) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681079912863791333380) (lf 1026932871938179148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 3162371) (lf 792710506137124876) (lf 3162371) (lf 3162371)) (lf 1053936877918584843)) (node (node (lf 3422904355) (lf 1117021358502264872) (lf 3422904355) (lf 3422904355)) (node (lf 8707854109071898132620) (lf 1103496267847827476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3522857) (lf 7674755343157132083220) (lf 3522857) (lf 3522857)) (lf 1026932871938015243))) (node (node (node (lf 79790579942186610048679940) (lf 100059182432280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 1026937269984591924) (lf 95119232770189) (lf 95119232770189)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 7305658340891777351716) (lf 3359079) (lf 3359079))) (node (node (lf 11879587985) (lf 954848888546983964) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 9150539925943575281722) (lf 34638576050203) (lf 34638576050203)) (node (lf 3014736) (lf 6051198665889813790732) (lf 3014736) (lf 3014736)) (node (lf 136348770959384) (lf 15570763864) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 102814874558611) (lf 6040223784) (lf 102814874558611) (lf 102814874558611)) (node (lf 40136939708425) (lf 8486529211176512684116) (lf 40136939708425) (lf 40136939708425)) (node (lf 3178765) (lf 675621312126959636) (lf 3178765) (lf 3178765)) (lf 9060483124)) (node (node (lf 29140078370853) (lf 819749696624312364) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912656949392) (lf 134701180813348) (lf 114912656949392) (lf 114912656949392)) (node (lf 3375413) (lf 792716002353086486) (lf 3375413) (lf 3375413)) (lf 1117009263874179083)))) (node (node (node (node (lf 548899) (lf 136348502524000) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8486457131592242069548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 134154714497172) (lf 1103496269726875696) (lf 134154714497172) (lf 134154714497172)) (node (lf 3342661) (lf 6125057707475405668378) (lf 3342661) (lf 3342661))) (node (node (lf 42334217674757) (lf 918836583665713176) (lf 42334217674757) (lf 42334217674757)) (node (lf 1450159) (lf 837769592289312822) (lf 1450159) (lf 1450159)) (node (lf 1612353544697692198) (lf 6272631650169745866760) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 7527091322972686172188) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432179320012783646) (lf 954873078205808712) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 134155586912434) (lf 6125012663782550487052) (lf 134155586912434) (lf 134155586912434)) (lf 100064618266664)) (node (node (lf 103914654638221) (lf 954873077803057192) (lf 103914654638221) (lf 103914654638221)) (node (lf 50032947060803) (lf 1103458883646619656) (lf 50032947060803) (lf 50032947060803)) (node (lf 3277079) (lf 6493992585651732906004) (lf 3277079) (lf 3277079)) (lf 100064618610742))) (node (node (node (lf 7158066364012550996100) (lf 85768349646872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 100061598367796) (lf 1400875) (lf 1400875)) (node (lf 66526963769369) (lf 16443572312) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244369) (lf 101165405241370) (lf 3244369) (lf 3244369))) (node (node (lf 253969) (lf 112156629106712) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 954863183003811894) (lf 12282388643) (lf 12282388643)) (node (lf 136904835915977) (lf 1044926382142177288) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539325) (lf 7674737338654227218470) (lf 3539325) (lf 3539325))) (node (node (lf 84022336846697872777953286) (lf 8486421093999130017820) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 8634103157169387765832) (lf 14161600707) (lf 14161600707)) (node (lf 206716307144792) (lf 828752500785184780) (lf 206716307144792) (lf 206716307144792)) (lf 136348770959400)) (node (node (lf 53328528777241) (lf 1035944469373550632) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495239061920104516) (lf 1103463281961631756) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3277089) (lf 7674638249566820237332) (lf 3277089) (lf 3277089)) (lf 1053944576715079738))) (node (node (node (lf 11074183301) (lf 136347495235608) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1035937872303685684) (lf 1417261) (lf 1417261)) (node (lf 193520556769312) (lf 6124985639985762959368) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375457) (lf 747685504979615776) (lf 3375457) (lf 3375457))) (node (node (lf 2214731785) (lf 128649974775832) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 7822320309438543102010) (lf 101717107957911) (lf 101717107957911)) (node (lf 1062978719843958954) (lf 74772696825864) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 112159246352408) (lf 127555160703024) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 48930482233353) (lf 918828887084204072) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630151028807) (lf 8486529206778466173004) (lf 56630151028807) (lf 56630151028807)) (node (lf 3260675) (lf 936849886958714892) (lf 3260675) (lf 3260675)) (lf 102263641554996)) (node (node (lf 15235063971) (lf 954857684640104492) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 134705744887830) (lf 5436465223) (lf 5436465223)) (node (lf 3260715) (lf 6125039690877872898070) (lf 3260715) (lf 3260715)) (lf 1053954472319729740))) (node (node (node (lf 79174032212100) (lf 116553870114840) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 6443188276) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634112179769926238370) (lf 675614715057192968) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359083) (lf 765702100767555620) (lf 3359083) (lf 3359083))) (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 1053944574500356154) (lf 102816351084699) (lf 102816351084699)) (node (lf 24696717360) (lf 828743704692031500) (lf 24696717360) (lf 24696717360)) (node (lf 819740903416971292) (lf 936857579513495620) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 102264984453258) (lf 128649974415400) (lf 102264984453258) (lf 102264984453258)) (node (lf 48933703852101) (lf 9150639019429028773972) (lf 48933703852101) (lf 48933703852101)) (node (lf 3293453) (lf 693635711039127572) (lf 3293453) (lf 3293453)) (lf 125351036878859)) (node (node (lf 55528894275589) (lf 8412553061706957799468) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107603027) (lf 134705745002532) (lf 6107603027) (lf 6107603027)) (node (lf 3506485) (lf 101165136805910) (lf 3506485) (lf 3506485)) (lf 125351037190155)))) (node (node (node (node (lf 1204357) (lf 1035953267949748324) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1026915279752085548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728663) (lf 16442392638) (lf 1728663) (lf 1728663)) (node (lf 3260743) (lf 738675005445144602) (lf 3260743) (lf 3260743))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 7822320307239519846454) (lf 1450033) (lf 1450033)) (node (lf 128108608643271) (lf 738665110243147784) (lf 128108608643271) (lf 128108608643271)) (node (lf 3449251) (lf 1044931881713664038) (lf 3449251) (lf 3449251))) (node (node (lf 83417800140907063963435012) (lf 8486322014807327686684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685090977) (lf 8634031099575349706824) (lf 12685090977) (lf 12685090977)) (node (lf 958549) (lf 7305604284502109274124) (lf 958549) (lf 958549)) (lf 116553870016519)) (node (node (lf 8117288054694580748428) (lf 1053952271081603112) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 1103472077786349576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3490073) (lf 7674584206371291693076) (lf 3490073) (lf 3490073)) (lf 1035927979182309430))) (node (node (node (lf 2483101701) (lf 94560953106456) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 1116992771199516724) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033349713947) (lf 6051162634893771505672) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424597) (lf 6125057710773940551712) (lf 3424597) (lf 3424597))) (node (node (lf 81605370723245044590002182) (lf 1117004865827602456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 9150539923744552026166) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117020816129425608) (lf 7305703361494888349704) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 85770966892568) (lf 7453277332776530870314) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 10256632915856606773254) (lf 8486457122796149047324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1017928978064261315) (lf 954875277631717452) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 3113076) (lf 738667310608580620) (lf 3113076) (lf 3113076)) (lf 918828887084204043)) (node (node (lf 10625756950164884619280) (lf 125351037190184) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724082829) (lf 1103490769752735756) (lf 114912724082829) (lf 114912724082829)) (node (lf 3211559) (lf 101165002588180) (lf 3211559) (lf 3211559)) (lf 918844280247222279))) (node (node (node (lf 319495) (lf 900814488306286616) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 112156226453556) (lf 26941055082509) (lf 26941055082509)) (node (lf 6913040483) (lf 666607515802435592) (lf 6913040483) (lf 6913040483)) (node (lf 3514795) (lf 792721501253402656) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 1117018059967332376) (lf 5436088337) (lf 5436088337)) (node (lf 101167352135830) (lf 8486403096093294919738) (lf 101167352135830) (lf 101167352135830)) (node (lf 15906676941) (lf 1044943974328483848) (lf 15906676941) (lf 15906676941)) (node (lf 9328869400) (lf 111063023042628) (lf 9328869400) (lf 9328869400))) (node (node (lf 1269787) (lf 1026915279751708712) (lf 1269787) (lf 1269787)) (node (lf 12027736546106405347334) (lf 9150639015030982262860) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 3482023) (lf 127552744783884) (lf 3482023) (lf 3482023)) (lf 112159514787892)) (node (node (lf 12013887651) (lf 1035922479140732972) (lf 12013887651) (lf 12013887651)) (node (lf 53331750395977) (lf 1103473178908606496) (lf 53331750395977) (lf 53331750395977)) (node (lf 3440941) (lf 6272631657866327261206) (lf 3440941) (lf 3440941)) (lf 116554675683339))) (node (node (node (lf 1138699) (lf 126450682724376) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 136347495645236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13134604253569890156580) (lf 6125012661583527231496) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506539) (lf 792723698531827748) (lf 3506539) (lf 3506539))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 1053944574500405306) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931)) (node (lf 85771235835932) (lf 127557308121156) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 15944730714125) (lf 918834384642424872) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039078920) (lf 136347495694426) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 3244303) (lf 693635712381304852) (lf 3244303) (lf 3244303)) (lf 126453166161972)) (node (node (lf 94569074278532) (lf 900814489514475564) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916739) (lf 134702523793446) (lf 14295916739) (lf 14295916739)) (node (lf 3359035) (lf 891795195497594902) (lf 3359035) (lf 3359035)) (lf 128652189450330))))) (node (node (node (node (node (lf 286725) (lf 125351037239307) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 918828888023990316) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933972254741) (lf 134701315194918) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277119) (lf 6125039693076896153626) (lf 3277119) (lf 3277119))) (node (node (lf 1155211) (lf 918834384642424856) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1035953265466703924) (lf 3288719399) (lf 3288719399)) (node (lf 1099008067021611234) (lf 6493974564656153624584) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3457393) (lf 909828290805055524) (lf 3457393) (lf 3457393))) (node (node (lf 12013723795) (lf 954848888547082268) (lf 12013723795) (lf 12013723795)) (node (lf 1548461) (lf 7822338331533634011208) (lf 1548461) (lf 1548461)) (node (lf 13651122103079349665842) (lf 6051207673089068548108) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1116978478823964700) (lf 127557308186704) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 88521223397525) (lf 1035927976698888232) (lf 88521223397525) (lf 88521223397525)) (node (lf 114362699792520) (lf 1035953265466703968) (lf 114362699792520) (lf 114362699792520)) (node (lf 3195157) (lf 720657308803399700) (lf 3195157) (lf 3195157)) (lf 136348770959412))) (node (node (node (lf 1597575) (lf 1117021359777448042) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 1116987273641721900) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769429) (lf 16443572292) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244363) (lf 828753601236353050) (lf 3244363) (lf 3244363))) (node (node (lf 112711552835717) (lf 954873077803057176) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409680) (lf 9150485880549023481910) (lf 97318457409680) (lf 97318457409680)) (node (lf 15504007367) (lf 1044925282630533128) (lf 15504007367) (lf 15504007367)) (node (lf 3219847) (lf 936849888703545382) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 9150422815860589019164) (lf 85771907383428) (lf 85771907383428)) (node (lf 12617908384) (lf 1053952271081750600) (lf 12617908384) (lf 12617908384)) (node (lf 8121147495) (lf 6125039685380314759180) (lf 8121147495) (lf 8121147495)) (lf 9328869416)) (node (node (lf 2214846491) (lf 1026932871938015272) (lf 2214846491) (lf 2214846491)) (node (lf 1053954476615417994) (lf 134699301715976) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3293467) (lf 747678906165018644) (lf 3293467) (lf 3293467)) (lf 954865384912748602))) (node (node (node (lf 4630683653) (lf 112155286634520) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1035930175722176564) (lf 129205167038635) (lf 129205167038635)) (node (lf 1558295504352788506) (lf 7453115184498247565320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277145) (lf 7674584212968361459744) (lf 3277145) (lf 3277145))) (node (node (lf 1433735) (lf 1117009263874179096) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 1035927976699232310) (lf 1499191) (lf 1499191)) (node (lf 199018786078762) (lf 936849886690279432) (lf 199018786078762) (lf 199018786078762)) (node (lf 9060122648) (lf 936849888971980842) (lf 9060122648) (lf 9060122648))) (node (node (lf 48929945346069) (lf 1116978477548699676) (lf 48929945346069) (lf 48929945346069)) (node (lf 55531042054213) (lf 1026932871938129996) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941693) (lf 7453250294686092181516) (lf 1941693) (lf 1941693)) (lf 94564442800139)) (node (node (lf 2885984291) (lf 136347495694376) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472298815690) (lf 1103473178103300116) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 3408169) (lf 81369766592532) (lf 3408169) (lf 3408169)) (lf 1026930672914726923))) (node (node (node (lf 1630343) (lf 1026915279751708696) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 1117004865827602484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15369789635) (lf 666607517547266056) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 6494001601647080685604) (lf 3457381) (lf 3457381))) (node (node (lf 10805715081) (lf 819740897712603164) (lf 10805715081) (lf 10805715081)) (node (lf 16644513974) (lf 9150503897146556252218) (lf 16644513974) (lf 16644513974)) (node (lf 1925295) (lf 5534689831825006821388) (lf 1925295) (lf 1925295)) (node (lf 136347495104519) (lf 127556906319946) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 50031738707987) (lf 109955995041832) (lf 50031738707987) (lf 50031738707987)) (node (lf 1646665) (lf 1035944469373648980) (lf 1646665) (lf 1646665)) (node (lf 3260681) (lf 6272568606372032331796) (lf 3260681) (lf 3260681)) (lf 9060433972)) (node (node (lf 29140078338083) (lf 7527091331768779194412) (lf 29140078338083) (lf 29140078338083)) (node (lf 101553310987325458780586000) (lf 1103473179177041956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211569) (lf 747680007421476886) (lf 3211569) (lf 3211569)) (lf 1053958870366240852)))) (node (node (node (node (lf 548875) (lf 128651921014880) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 954857685043019820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308434414017740820) (lf 134702523875376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178821) (lf 7453205266386399789082) (lf 3178821) (lf 3178821))) (node (node (lf 1155085) (lf 1026920777309929496) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1117019159478976564) (lf 4228243495) (lf 4228243495)) (node (lf 1099008067021611172) (lf 7674566185375712411656) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3391859) (lf 936838888352776228) (lf 3391859) (lf 3391859))) (node (node (lf 7748434236364146507923) (lf 1053928081825628188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148511) (lf 8486421118188385828936) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859795) (lf 7453160222693544607756) (lf 1859795) (lf 1859795)) (lf 9060122664)) (node (node (lf 121506572230805) (lf 102261024309288) (lf 121506572230805) (lf 121506572230805)) (node (lf 127557309112456) (lf 1117021358502264928) (lf 127557309112456) (lf 127557309112456)) (node (lf 3162391) (lf 720657310145576980) (lf 3162391) (lf 3162391)) (lf 954863185889493046))) (node (node (node (lf 1335443) (lf 819740897712504856) (lf 1335443) (lf 1335443)) (node (lf 1333088032240467976) (lf 900819985864507444) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 66526426865689) (lf 114357061746768) (lf 66526426865689) (lf 66526426865689)) (node (lf 3490125) (lf 1044926383350136858) (lf 3490125) (lf 3490125))) (node (node (lf 7527046280383705464964) (lf 1035937872303685656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 8412634131997808754742) (lf 3557187603) (lf 3557187603)) (node (lf 1044962122311188646) (lf 7305658325498614562824) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3441021) (lf 891803990382641190) (lf 3441021) (lf 3441021))) (node (node (lf 954848892909928580) (lf 8412616103305648078876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033730115) (lf 1053952271081799752) (lf 5033730115) (lf 5033730115)) (node (lf 1693419988264583256) (lf 7453205258689818394636) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 126450682626059)) (node (node (lf 4228112411) (lf 116554273030184) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 134699301928968) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178785) (lf 747678907909849108) (lf 3178785) (lf 3178785)) (lf 1035930175722176523))) (node (node (node (lf 11074084997) (lf 125351036780568) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 109957203165236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510263619740) (lf 5682263782215928414216) (lf 121510263619740) (lf 121510263619740)) (node (lf 3473755) (lf 747685503637438496) (lf 3473755) (lf 3473755))) (node (node (lf 2214731789) (lf 136347495645208) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 9150611981338590085174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772442827) (lf 891787497708224520) (lf 15772442827) (lf 15772442827)) (node (lf 102263909990424) (lf 127554758049834) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 18143619751945) (lf 94561490010152) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115941660810297348) (lf 1035940071327137868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 3187075) (lf 1044931879968833548) (lf 3187075) (lf 3187075)) (lf 1116987274916986924)) (node (node (lf 11208532131) (lf 819749693805723692) (lf 11208532131) (lf 11208532131)) (node (lf 1062970472097464460) (lf 134700107235348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3162411) (lf 936830092259754004) (lf 3162411) (lf 3162411)) (lf 1026932874555457612))) (node (node (node (lf 79791760533807327459983364) (lf 102258474123288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 1035944469373550644) (lf 130304007577765) (lf 130304007577765)) (node (lf 15504007331) (lf 6272568599774962565128) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 747687704002871332) (lf 3408231) (lf 3408231))) (node (node (lf 14027071633) (lf 85767947091996) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629418) (lf 102261024571450) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 3014704) (lf 6124985642184786214924) (lf 3014704) (lf 3014704)) (node (lf 774704907143184412) (lf 108857557303358) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 85772310036618) (lf 6442876968) (lf 85772310036618) (lf 85772310036618)) (node (lf 48933703852103) (lf 8634103163766457532500) (lf 48933703852103) (lf 48933703852103)) (node (lf 3195149) (lf 675621313871790100) (lf 3195149) (lf 3195149)) (lf 6442876939)) (node (node (lf 55528357437477) (lf 8412535047308448284716) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027423888) (lf 1103490771363348516) (lf 14027423888) (lf 14027423888)) (node (lf 3391797) (lf 7305703369191469744150) (lf 3391797) (lf 3391797)) (lf 1117009265149542484)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495694347) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 8634031084182186917932) (lf 127005875298467) (lf 127005875298467)) (node (lf 1098999269653364884) (lf 134701986283568) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162439) (lf 6272631660065350516762) (lf 3162439) (lf 3162439))) (node (node (lf 42334217805837) (lf 954865381221548056) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 837769592691966006) (lf 11745452199) (lf 11745452199)) (node (lf 13208400238163494748198) (lf 6493992579054663139336) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375481) (lf 828759099599880230) (lf 3375481) (lf 3375481))) (node (node (lf 29138736029701) (lf 7822239228152575868956) (lf 29138736029701) (lf 29138736029701)) (node (lf 1432179319744348190) (lf 954873078608461896) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 2007157) (lf 828747003226963980) (lf 2007157) (lf 2007157)) (lf 100059182333963)) (node (node (lf 121506840682637) (lf 109957203165224) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979623499) (lf 1103463281693196296) (lf 58829979623499) (lf 58829979623499)) (node (lf 3293463) (lf 738671706910261268) (lf 3293463) (lf 3293463)) (lf 100064887046198))) (node (node (node (lf 1089541) (lf 1026906483658555416) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 100062001020980) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526426767385) (lf 5460866824533992112136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342673) (lf 127555698114586) (lf 3342673) (lf 3342673))) (node (node (lf 647185) (lf 1026932871938015256) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 136904835899593) (lf 6494019600652427411464) (lf 136904835899593) (lf 136904835899593)) (node (lf 3383707) (lf 891803991590617126) (lf 3383707) (lf 3383707))) (node (node (lf 10256524826167014998022) (lf 9150503880653881835548) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 16712106216) (lf 738667309266403340) (lf 16712106216) (lf 16712106216)) (lf 94561490010123)) (node (node (lf 10625473221738958618640) (lf 1053958868151468072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1495239061920104460) (lf 1103472078054785036) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3227941) (lf 792714904183635988) (lf 3227941) (lf 3227941)) (lf 1116994971229945914))) (node (node (node (lf 738671712145571973) (lf 94561490010136) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26941055131685) (lf 1053952271081603124) (lf 26941055131685) (lf 26941055131685)) (node (lf 193520556703776) (lf 6272559592575707807752) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408225) (lf 792721499911225376) (lf 3408225) (lf 3408225))) (node (node (lf 3288473609) (lf 136347495694360) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 900822186095870010) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906726117) (lf 127552476184584) (lf 15906726117) (lf 15906726117)) (node (lf 116557292929048) (lf 12348751934) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 10330320810210796666888) (lf 954857684640038952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027628456416746422278) (lf 8634103159368411021388) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 3318163) (lf 101164465717260) (lf 3318163) (lf 3318163)) (lf 102263909990452)) (node (node (lf 11476983971) (lf 94564040212524) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1103472078994309146) (lf 5302214727) (lf 5302214727)) (node (lf 3309867) (lf 828750302432985110) (lf 3309867) (lf 3309867)) (lf 1117004867103031372))) (node (node (node (lf 900799099506311300) (lf 6040223768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6936768500368374268044) (lf 125351037190196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1876069) (lf 675614716802023432) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 765702102512386084) (lf 3391851) (lf 3391851))) (node (node (lf 1543675923) (lf 774704901304713244) (lf 1543675923) (lf 1543675923)) (node (lf 103366643826858) (lf 1116994970223067194) (lf 103366643826858) (lf 103366643826858)) (node (lf 958563) (lf 666609714825691148) (lf 958563) (lf 958563)) (node (lf 837755301926486044) (lf 108857557303364) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 1286173) (lf 136347495333928) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 125351037239386) (lf 44535120437257) (lf 44535120437257)) (node (lf 3326221) (lf 7305604288900155785236) (lf 3326221) (lf 3326221)) (lf 125353654517812)) (node (node (lf 88255274378863047984037892) (lf 9150422824656682041388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107586627) (lf 1103475378334548006) (lf 6107586627) (lf 6107586627)) (node (lf 3522869) (lf 82469278171158) (lf 3522869) (lf 3522869)) (lf 125353654517850)))) (node (node (node (node (lf 1335429) (lf 1053967664244621323) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 1116987273641672748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14161600663) (lf 16443572286) (lf 14161600663) (lf 14161600663)) (node (lf 3293511) (lf 738675005847797786) (lf 3293511) (lf 3293511))) (node (node (lf 95118293082253) (lf 1035930175722176536) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703017) (lf 900819987072614454) (lf 3288703017) (lf 3288703017)) (node (lf 128108608643239) (lf 7305649318299359805448) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473785) (lf 101166210334758) (lf 3473785) (lf 3473785))) (node (node (lf 83418980732527781374738436) (lf 9150404801462079504412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025441) (lf 9150539933640156676168) (lf 12685025441) (lf 12685025441)) (node (lf 958517) (lf 7453178237092054122508) (lf 958517) (lf 958517)) (lf 116557292929064)) (node (node (lf 8117414157133615939732) (lf 1117002666804314152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291179273090748661770) (lf 1103473177297993736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3522841) (lf 738671708655091732) (lf 3522841) (lf 3522841)) (lf 1053942375476805643))) (node (node (node (lf 4630585349) (lf 3489988632) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 900822184887795764) (lf 58827831861283) (lf 58827831861283)) (node (lf 190221619183690) (lf 6124949611188743929864) (lf 190221619183690) (lf 190221619183690)) (node (lf 3473749) (lf 6493992592248802672672) (lf 3473749) (lf 3473749))) (node (node (lf 1187979) (lf 116554675683352) (lf 1187979) (lf 1187979)) (node (lf 1387172460461703204) (lf 100062001315894) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136355080093896) (lf 792708307113869320) (lf 136355080093896) (lf 136355080093896)) (node (lf 85771235328024) (lf 7674638261661448142890) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 12282159251) (lf 9150539909450900865052) (lf 12282159251) (lf 12282159251)) (node (lf 42336097181763) (lf 8412670172889455689804) (lf 42336097181763) (lf 42336097181763)) (node (lf 2007277) (lf 1044925282898968588) (lf 2007277) (lf 2007277)) (lf 954857684640038919)) (node (node (lf 10805813393) (lf 136347495645224) (lf 10805813393) (lf 10805813393)) (node (lf 121509793849485) (lf 936825696159399948) (lf 121509793849485) (lf 121509793849485)) (node (lf 3227943) (lf 81369766543380) (lf 3227943) (lf 3227943)) (lf 918844284475113544))) (node (node (node (lf 581639) (lf 918828887084204056) (lf 581639) (lf 581639)) (node (lf 1351106279510458404) (lf 112156629106740) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7181475939) (lf 666607516205088776) (lf 7181475939) (lf 7181475939)) (node (lf 3539297) (lf 936849888300892192) (lf 3539297) (lf 3539297))) (node (node (lf 9731940489) (lf 1117019159478976536) (lf 9731940489) (lf 9731940489)) (node (lf 828762948696850582) (lf 8633977048683239768122) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15906676909) (lf 7674755336560062316552) (lf 15906676909) (lf 15906676909)) (node (lf 9060483096) (lf 114361557975108) (lf 9060483096) (lf 9060483096))) (node (node (lf 50029859676187) (lf 1035922479140667432) (lf 50029859676187) (lf 50029859676187)) (node (lf 13490512067) (lf 116554675732564) (lf 13490512067) (lf 13490512067)) (node (lf 3514795) (lf 5682272796012252938260) (lf 3514795) (lf 3514795)) (lf 116553870114823)) (node (node (lf 15235113123) (lf 1053936877918650412) (lf 15235113123) (lf 15235113123)) (node (lf 5436448841) (lf 1103478676466827296) (lf 5436448841) (lf 5436448841)) (node (lf 3457325) (lf 6493992586751244533782) (lf 3457325) (lf 3457325)) (lf 116557561462868))) (node (node (node (lf 106507) (lf 128649974415384) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 125351037239348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1603345245796859940) (lf 6493947543058389352456) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3285391) (lf 792723698934480932) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 1116994970223116346) (lf 102816283967642) (lf 102816283967642)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899)) (node (lf 1026906486007955484) (lf 15569977412) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 18143888187405) (lf 954863182198259752) (lf 18143888187405) (lf 18143888187405)) (node (lf 128107132035271) (lf 1035953265466703962) (lf 128107132035271) (lf 128107132035271)) (node (lf 3260687) (lf 6051252713483388846100) (lf 3260687) (lf 3260687)) (lf 128649974415371)) (node (node (lf 125355869642914) (lf 900814489917128748) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916691) (lf 134701314981926) (lf 14295916691) (lf 14295916691)) (node (lf 3506491) (lf 7674755344256643710998) (lf 3506491) (lf 3506491)) (lf 136348502523994))))) (node (node (node (node (node (lf 548869) (lf 125353654517856) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 918828888426643500) (lf 1368103) (lf 1368103)) (node (lf 12544308436063486623812) (lf 134705745018918) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3309887) (lf 828750302701420570) (lf 3309887) (lf 3309887))) (node (node (lf 1269899) (lf 954863182198259736) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 1053967664244621364) (lf 4228259887) (lf 4228259887)) (node (lf 9003074085041039229092) (lf 828750301493461000) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3482023) (lf 127555698196516) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 85768349843484) (lf 14161207443) (lf 14161207443)) (node (lf 1548445) (lf 918844281186779208) (lf 1548445) (lf 1548445)) (node (lf 2007267) (lf 6272568601973985820684) (lf 2007267) (lf 2007267)) (lf 94567060045864)) (node (node (lf 88521223397517) (lf 1116992771199516712) (lf 88521223397517) (lf 88521223397517)) (node (lf 1044949476249747592) (lf 1053967664244621408) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3227925) (lf 7305631310497920057364) (lf 3227925) (lf 3227925)) (lf 837769595577647158))) (node (node (node (lf 1204363) (lf 85764591550488) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9150611975841031946284) (lf 26940786663433) (lf 26940786663433)) (node (lf 53332287332377) (lf 134703462678598) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375437) (lf 747682205102555162) (lf 3375437) (lf 3375437))) (node (node (lf 112711552966797) (lf 109957203165208) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 15504007335) (lf 6494001586253917896712) (lf 15504007335) (lf 15504007335)) (node (lf 3375485) (lf 101166210547750) (lf 3375485) (lf 3375485))) (node (node (lf 954848892909928580) (lf 7822320292945868685340) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12349472928) (lf 1117002666804461640) (lf 12349472928) (lf 12349472928)) (node (lf 8121147447) (lf 6493974566855176880140) (lf 8121147447) (lf 8121147447)) (lf 9060483112)) (node (node (lf 2214846487) (lf 1035940071326973992) (lf 2214846487) (lf 2214846487)) (node (lf 128656485138570) (lf 134699301765128) (lf 128656485138570) (lf 128656485138570)) (node (lf 3440925) (lf 747678906567671828) (lf 3440925) (lf 3440925)) (lf 102260621656075))) (node (node (node (lf 4630814725) (lf 116553870016536) (lf 4630814725) (lf 4630814725)) (node (lf 129205167055019) (lf 1116994970222805044) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045)) (node (lf 3359067) (lf 738678305724858400) (lf 3359067) (lf 3359067))) (node (node (lf 95667176423558) (lf 6443188248) (lf 95667176423558) (lf 95667176423558)) (node (lf 34638307680295) (lf 1053942375477149750) (lf 34638307680295) (lf 34638307680295)) (node (lf 199018785882154) (lf 101164197281800) (lf 199018785882154) (lf 199018785882154)) (node (lf 9328558104) (lf 101166478983210) (lf 9328558104) (lf 9328558104))) (node (node (lf 18143619768329) (lf 8486529180390187106332) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042086981) (lf 1053954470105006156) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810621) (lf 765688908372852748) (lf 1810621) (lf 1810621)) (lf 94567328907308)) (node (node (lf 3422855203) (lf 1117018059967332392) (lf 3422855203) (lf 3422855203)) (node (lf 990906280989769868) (lf 1103478675661520916) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3424553) (lf 7674737328758622568468) (lf 3424553) (lf 3424553)) (lf 1026930675532202056))) (node (node (node (lf 1122313) (lf 1035922479140667416) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 116554273030196) (lf 97318390292645) (lf 97318390292645)) (node (lf 15369789603) (lf 5903633718300100444168) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 828753601907441700) (lf 3506533) (lf 3506533))) (node (node (lf 11879456905) (lf 900805692213231644) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 954865381624414266) (lf 1531963) (lf 1531963)) (node (lf 1892527) (lf 5682263784414951669772) (lf 1892527) (lf 1892527)) (node (lf 136348502523928) (lf 114361558040656) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 85231410240267290920763402) (lf 112155286732840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 44535120453701) (lf 1053958868151566420) (lf 44535120453701) (lf 44535120453701)) (node (lf 3293449) (lf 6493929535256949604372) (lf 3293449) (lf 3293449)) (lf 6040223755)) (node (node (lf 55528357404707) (lf 7822239236948668891180) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724066449) (lf 1103478676735262756) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337)) (lf 1117009263874179079)))) (node (node (node (node (lf 286739) (lf 128649974775819) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 954857685445673004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544308436063486509076) (lf 134701986119728) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195205) (lf 7674566195271317061658) (lf 3195205) (lf 3195205))) (node (node (lf 24740957921293) (lf 1116992771199516696) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702699) (lf 1117021358502264884) (lf 11879702699) (lf 11879702699)) (node (lf 1892455) (lf 720650713075810312) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 1044949473765752868) (lf 3424627) (lf 3424627))) (node (node (lf 1220629) (lf 1116978477548339228) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 8633995070778330677320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859763) (lf 7674521151578461880332) (lf 1859763) (lf 1859763)) (lf 3489988619)) (node (node (lf 88521223348365) (lf 1116994970222805032) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 9150621013826612281444) (lf 1663051) (lf 1663051)) (node (lf 3211543) (lf 6125057704176870785044) (lf 3211543) (lf 3211543)) (lf 100061598367755))) (node (node (node (lf 1597587) (lf 837755296490422296) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508168) (lf 918834384642424884) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 66526963769417) (lf 127557308424272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3539277) (lf 828755800259641370) (lf 3539277) (lf 3539277))) (node (node (lf 7527046286980976582794) (lf 1053952271081603096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 136904835916005) (lf 7674593206973476683784) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473789) (lf 936839987327434790) (lf 3473789) (lf 3473789))) (node (node (lf 116558702747780) (lf 9150485866255372320796) (lf 116558702747780) (lf 116558702747780)) (node (lf 5033746499) (lf 1117002666804510792) (lf 5033746499) (lf 5033746499)) (node (lf 206716307161204) (lf 7674566187574735667212) (lf 206716307161204) (lf 206716307161204)) (lf 126453166161960)) (node (node (lf 4228112407) (lf 116554675683368) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 134705744773128) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211553) (lf 6494019607249497178132) (lf 3211553) (lf 3211553)) (lf 1035930178205564986))) (node (node (node (lf 10000375941) (lf 126450682626072) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 109957605818420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53332287299617) (lf 5903624711100845686792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490139) (lf 7453232291282698944544) (lf 3490139) (lf 3490139))) (node (node (lf 3288473613) (lf 125351037239320) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 9150620988537844842550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442795) (lf 909801896486141960) (lf 15772442795) (lf 15772442795)) (node (lf 109960223064088) (lf 127555698294832) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 48930482233365) (lf 819749693805658152) (lf 48930482233365) (lf 48930482233365)) (node (lf 97926681115943860034904068) (lf 1053954470105055308) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 3195139) (lf 101164465553420) (lf 3195139) (lf 3195139)) (lf 100064618266676)) (node (node (lf 11476967587) (lf 900814488306352172) (lf 11476967587) (lf 11476967587)) (node (lf 1062970472298815628) (lf 134705744871444) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 3195179) (lf 127553281654804) (lf 3195179) (lf 3195179)) (lf 1035940071326973963))) (node (node (node (lf 79791760605864921497911300) (lf 109955995041816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 1053958868151468084) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772442819) (lf 6493929528659879837704) (lf 15772442819) (lf 15772442819)) (node (lf 3424615) (lf 1044926384021225508) (lf 3424615) (lf 3424615))) (node (node (lf 14027202705) (lf 85768349745180) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 1026922976333479994) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 24696717360) (lf 6272559594774731063308) (lf 24696717360) (lf 24696717360)) (node (lf 85770967089180) (lf 936859778536783934) (lf 85770967089180) (lf 85770967089180))) (node (node (lf 102265051635850) (lf 125351036878888) (lf 102265051635850) (lf 102265051635850)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 3244301) (lf 6051225691885624573972) (lf 3244301) (lf 3244301)) (lf 9328918580)) (node (node (lf 55528894308389) (lf 9150404810258172526636) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027391120) (lf 1103496268921569316) (lf 14027391120) (lf 14027391120)) (node (lf 3424565) (lf 7674638250666331865110) (lf 3424565) (lf 3424565)) (lf 6443188235)))) (node (node (node (node (lf 1106053) (lf 136348770959456) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 134155184283796) (lf 134705745100848) (lf 134155184283796) (lf 134155184283796)) (node (lf 3211591) (lf 6493992588950267789338) (lf 3211591) (lf 3211591))) (node (node (lf 80999653353768227677749252) (lf 102260621656088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433771) (lf 8412553067204515938358) (lf 1433771) (lf 1433771)) (node (lf 1612353544697462822) (lf 828752500516749320) (lf 1612353544697462822) (lf 1612353544697462822)) (node (lf 3408249) (lf 7305703377987562766374) (lf 3408249) (lf 3408249))) (node (node (lf 46732801155093) (lf 819740900531290140) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732412989545260630046) (lf 8412670170690432434248) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 991349) (lf 693631312589963276) (lf 991349) (lf 991349)) (lf 109960223064104)) (node (node (lf 121506572181645) (lf 109957605818408) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 1103466580228128776) (lf 58829979639883) (lf 58829979639883)) (node (lf 3326231) (lf 738671707312914452) (lf 3326231) (lf 3326231)) (lf 1026920779659116598))) (node (node (node (lf 872488965) (lf 1035913683047514136) (lf 872488965) (lf 872488965)) (node (lf 32438613270563) (lf 1026920777309929524) (lf 32438613270563) (lf 32438613270563)) (node (lf 12691792317210304249880) (lf 5682227753418909384712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3375445) (lf 7674755346455666966554) (lf 3375445) (lf 3375445))) (node (node (lf 647199) (lf 1035940071326973976) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 8486457137089800208438) (lf 12550824099) (lf 12550824099)) (node (lf 136355080093924) (lf 765686709349597192) (lf 136355080093924) (lf 136355080093924)) (node (lf 9060024331) (lf 936839987864404006) (lf 9060024331) (lf 9060024331))) (node (node (lf 10256632912558071889926) (lf 954848889352650780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161633475) (lf 9150620998433449492552) (lf 14161633475) (lf 14161633475)) (node (lf 16712106168) (lf 7453223273088327909388) (lf 16712106168) (lf 16712106168)) (lf 94567328546860)) (node (node (lf 87046200935750735069642768) (lf 1117009263874179112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1495237412451287052) (lf 1103473177566429196) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3309861) (lf 101165002375188) (lf 3309861) (lf 3309861)) (lf 1116994970222805003))) (node (node (node (lf 73735) (lf 819749693805658136) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1117002666804314164) (lf 26941055131661) (lf 26941055131661)) (node (lf 1585320401054597152) (lf 6493920521460625080328) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440993) (lf 7305703374689027883040) (lf 3440993) (lf 3440993))) (node (node (lf 5435957257) (lf 1035953265466703896) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 900822186498523194) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906726093) (lf 7674737322161552801800) (lf 15906726093) (lf 15906726093)) (node (lf 116557561364504) (lf 15570763838) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 10330573015638421454868) (lf 94564040146984) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3350935) (lf 127555697999884) (lf 3350935) (lf 3350935)) (lf 112159246352436)) (node (node (lf 12013854883) (lf 94564442865708) (lf 12013854883) (lf 12013854883)) (node (lf 1712209) (lf 765696606900404250) (lf 1712209) (lf 1712209)) (node (lf 3375405) (lf 720658409657204758) (lf 3375405) (lf 3375405)) (lf 116557561413716))) (node (node (node (lf 109960357789828) (lf 6442876952) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486564) (lf 126450683035700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1603345245797105732) (lf 5903651732698609958920) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3441003) (lf 1044928583044513828) (lf 3441003) (lf 3441003))) (node (node (lf 1812111379) (lf 6862963500321660567580) (lf 1812111379) (lf 1812111379)) (node (lf 103366643826842) (lf 1026922976333529146) (lf 103366643826842) (lf 103366643826842)) (node (lf 958547) (lf 666609715228344332) (lf 958547) (lf 958547)) (node (lf 954848891969896476) (lf 127556636950596) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 18143888236565) (lf 837769590141796392) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 126450683084890) (lf 48933166948361) (lf 48933166948361)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383)) (lf 126452897726516)) (node (node (lf 125905692565667) (lf 7527172396562072010796) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107586579) (lf 1103478676869480486) (lf 6107586579) (lf 6107586579)) (node (lf 3359031) (lf 909809593067536406) (lf 3359031) (lf 3359031)) (lf 126450683035659)))) (node (node (node (node (lf 1597573) (lf 1117018061242564708) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 1026915279752134700) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630359) (lf 134703462531140) (lf 1630359) (lf 1630359)) (node (lf 3342663) (lf 7453223280784909303834) (lf 3342663) (lf 3342663))) (node (node (lf 112710479126669) (lf 1053944574500093976) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215841098488869093392) (lf 900819987475267638) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15638257863) (lf 7453223270889304653832) (lf 15638257863) (lf 15638257863)) (node (lf 3506553) (lf 101166210383910) (lf 3506553) (lf 3506553))) (node (node (lf 83418980840614172431630340) (lf 7379535384781250838556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416589985) (lf 109957605965896) (lf 12416589985) (lf 12416589985)) (node (lf 2040053) (lf 7674539165976971395084) (lf 2040053) (lf 2040053)) (lf 116553870016523)) (node (node (lf 8117414157133615939724) (lf 954875276826345512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129206375243971) (lf 1103475376321282056) (lf 129206375243971) (lf 129206375243971)) (node (lf 3195163) (lf 6272640663966070390804) (lf 3195163) (lf 3195163)) (lf 1116992771199516683))) (node (node (node (lf 1409392645) (lf 100059182333976) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 918836583665713204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 190221619183642) (lf 6272523563778688778248) (lf 190221619183642) (lf 190221619183642)) (node (lf 3490133) (lf 738678303980027936) (lf 3490133) (lf 3490133))) (node (node (lf 1187975) (lf 1026937269984591896) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703188) (lf 1026920777310224438) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136355080077512) (lf 1044931879700398088) (lf 136355080077512) (lf 136355080077512)) (node (lf 9060024344) (lf 792726998811541546) (lf 9060024344) (lf 9060024344))) (node (node (lf 100065692762246) (lf 85768350154780) (lf 100065692762246) (lf 100065692762246)) (node (lf 46734412161093) (lf 8486457149184428113996) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261)) (lf 954857684640038923)) (node (node (lf 10805805200) (lf 125351037239336) (lf 10805805200) (lf 10805805200)) (node (lf 130305886871693) (lf 1103496267310956556) (lf 130305886871693) (lf 130305886871693)) (node (lf 3260711) (lf 891794094777991188) (lf 3260711) (lf 3260711)) (lf 954873081225707592))) (node (node (node (lf 1122439) (lf 954857684640038936) (lf 1122439) (lf 1122439)) (node (lf 11068262641749675245580) (lf 1026932871938015284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 101165807894560) (lf 3375461) (lf 3375461))) (node (node (lf 10805715085) (lf 1117021358502264856) (lf 10805715085) (lf 10805715085)) (node (lf 101167352037526) (lf 9150485882748046737466) (lf 101167352037526) (lf 101167352037526)) (node (lf 15906480301) (lf 936823495189987336) (lf 15906480301) (lf 15906480301)) (node (lf 125353386082328) (lf 15570763844) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 50029725442067) (lf 1116987273641295912) (lf 50029725442067) (lf 50029725442067)) (node (lf 15503794375) (lf 1026937269984641108) (lf 15503794375) (lf 15503794375)) (node (lf 3178761) (lf 5903633724897170210836) (lf 3178761) (lf 3178761)) (lf 116557292929076)) (node (node (lf 8338730055520019054755) (lf 1116987273641361452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6510223437) (lf 1103490771094913056) (lf 6510223437) (lf 6510223437)) (node (lf 3506477) (lf 738672808166719510) (lf 3506477) (lf 3506477)) (lf 1026937272601968724))) (node (node (node (lf 221195) (lf 136347495333912) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 126450683084852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130307766132963) (lf 693629113969360904) (lf 130307766132963) (lf 130307766132963)) (node (lf 3375473) (lf 7305703376888051138596) (lf 3375473) (lf 3375473))) (node (node (lf 12013707411) (lf 819740897712701468) (lf 12013707411) (lf 12013707411)) (node (lf 1548475) (lf 9150611983537613340730) (lf 1548475) (lf 1548475)) (node (lf 811091) (lf 666609716570521612) (lf 811091) (lf 811091)) (node (lf 1053928084040663068) (lf 936857580050448454) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 1279039888305635348) (lf 100061598367784) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 114912455614601) (lf 1117018059967332442) (lf 114912455614601) (lf 114912455614601)) (node (lf 3293455) (lf 6125039689778361270292) (lf 3293455) (lf 3293455)) (lf 128652189450292)) (node (node (lf 1026915284114751620) (lf 8412616112101741101100) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 134701315031078) (lf 1728707) (lf 1728707)) (node (lf 3522875) (lf 936831191771381782) (lf 3522875) (lf 3522875)) (lf 136347495645195))))))
set_option maxRecDepth 524288 in
private def p25998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4927e3c51d1f8d3db60448f6c9ecf02247b34f5b80a63d6a797c0e91e5d406607683ee8163021405840ad810a02b2243c521090d08660318218874b022c1d2422180c6088210ec0630439086e031821a843f018c10f425181120942124c0890491092e044824a849f022412745358a3e14d278dc0891e350d8e032836280f3017c03c40ab810a02aa054c085015102be04280ae890b1484242448d8a421232244c5210911122e290848a882f148c20b44138a46104a208c52308211056291841480eb017c03a45398a3e14e2788c0871e2105b6043816c82e3021c0b84f31809a3cc2785c0631e15405e26d85489f2301847c8501582a606da7d3c0611f4d11be2378032a02717c42eec6870bb9066e1828276827f018409f41998336151c0cc4fff89be09da6c4cd8902f205dc67d4d899a5a05ec6c445e580c23ffa2d1c081035a0bac2d181668b9f17942e74f9180923e42808c04901ba3ce2807c021005e0d8a18bc607062d168e2d182409f9f0c0417c45a39f9e168a303c6510c0d40362a383209ebb01347ae500b810e4002804c1ef1e3123de0bd88f6a00f0d7c2104fc59f8a0902126c089049915f602f804d00e910ee21d8f1c817715f405d5005809a3cea801c38100e9400607780c68b7316e404d4fff827e006c7c845898cfa16227fec0810aa13fee30a855e8aab015c04185551fc93fe6129829e9f330a247cc4ff781120a3c06343a381160e8a7fac0eb037d3fce0708ff180c60a440634fef86ea0f927e1cfc303753fae0d6807f1fd53fb616485c09fd703e416485509fd300dc04d4fe587a2015c1978fe49fcf015c7f2c36f06ad16062c080ba8aef15dc05d468d8d561a342824fe380ae089401d806a9f770bac18745e78ac6179a7d2c14701a6089c14285c180ae3eec32885c1041a003c0028fa49f77015c2b385951f753f8602b81470271181633e86048b4316442d04fad802a02ec7d6854e8bab19442ea4fdd835a01fc7ee46118d26184230fc6090c3d3f7e0c78f549fbb0c3c0b38fdb8c0e19442d245b98b7202ea135c05104d63f660e781fa8af315e405d4fd79f8606d27eac5630add08fe175823e9f2b018c7ca4fd3810208fa7e8c0fd03453f3e33e85d28ae7175432885729f9b14bc354c53b0d2e1aac3544fcb8be2172634385c88a63145c1f9842d0a613e561488f948c931aac32446998d361a622bfc57f017518e635586389f93147415582be9f8f0aac15e4fc581763eb42e745cd8d4617322dec6930b793f0e2d885638d26158a09ac05902693f060a381b48aa301642a845fb8d6a17ea7c0c51d057a3e04297456d8d4a15b278ec5050a763c743454f9d8a0a3e7432f4fbd8d4a173a7dac05b1f7916e62bb86a30ad5155e024804b0341155630f80bb0aae16022a6c5b90b8215342aa855f0c3a3ed22bdc57b01753ed67da806e8c331a4c30c4fbf8b82194430e4fbd8392083a7ddc06b000604ca2f2c6a50bc901ce02580729f73022c0634fb79f6e02ea2c8c6930b213ede2be8f490265154605d857b0aa2164409d45e98aaa17a27dac00706ad1636351858c9f5701647d54f9781763e5c2af4fb38cfa168a7d0cfa10b713ec60d581329f5f1a8c2dc459f8d4a167a30ac6a30c293eb6352857882df021c0b74fab81f23ea605d857b0aa2164409a4fa781f604fa2c9c5930cfa16fa7d2c13300d63e8e2c68fa18d46157a7cfc5af0b0b1a942c24f9d8d6a1a2a1d3c08b074d3e6e2aa85c08ceb1aac33a420581c20a920fec1fd003a08120b9c08702e53e660e4820c82e7040c0b94f978d4615da7cac1cd043101de02f80768d0b13b42adc55b0d093e4e00f803103f51a9e353853a9f2303940394f8f810e05ca7c6c35108413d7e21783e11ebd3e2e291844708213dde7bb85fa8a6f148c29b41d983ae07642894f6b860e112c7b5455d8a3e12cc29a4531881218fc298855d0d3d3e260d984529f0f14942964f8582c205fa7c1c3e108a13e0634b85ed8d5617b27bcc53b08aa3de43544f7f8a3e0b8c29b4f7d83a600ca2fbc6b50bed3dee22886391ef31aac32a4f778d6a17aa79fc2bf0bdf14ec79f85ee8ab31564354853a8b4f169c31dc69b0c75166e2ae859a9eeb014c0ff46378c6e191e35a86468d1f10fc282864b0d361a3a7b9c2f705f20adc1254f718b4e3dbe34d85ee9edb077414b824a9ed706f404f819e9ed30c1c2a44f67852a092a7b2c3f307ee3d8e1a48f61802a1834351854a9ebf14b422886578d321a6c32b41d183a2073c17d4f5d80be039c0394f5b81fe04927acc33107413d5e0458331074d3d5607d81249ea7049401682009ea30c0417d46018d4618027a7c3050a913d361b68cda9e97186c7a4c67d0b253d1e1b18f458936144a7a1c51908fa3d0629d86631e7f1a6c35641d383a2074c2894f3d81ca06fa79dc0e51e73017c0394f3781f6049a79ac05f070601d2799c51f0a6d3cc602f80e700e90e8604583a09e5f0dfc1f74f2d8a4e10cc2984f2b89be1424794c44b06121522793c509060e3c9622585489e470e54790c43d1e3f14ec3238f1d8d6a1a9a78dc4cb049b0a5c1264f198a2e14bc23c8f178d2e198635586609e2b14ec2ee86870d5d3c4e1ca84429e23042c0b64f0f8a2e149c2984f0d87f60ff40194f0b83aa0a541104f09841208aa296c5170a593c1e1ee83e116a1) (q (ReplayFast.packedGroup 6 0x10943f847e58fca10944084e338112021c7198ec705d63b52877c51b084a431268fc17d02ee347a876c29b09dd43ae06180bd054943a62ad86909017202c34550e7a126101a872c5470651438e28b9080a1c31ee43c390df8a4e4372698c17b1a61437628b8fcc9aab38cc0bd8d54a1b70a540ea821aa1b30a4486a50d79362267c1a0899285db08ec35385fb05d907760ed81dd0a2543560e6821aa1a703ac06350d1851e0a92867c28f04ce073c12450cd87e610fa865cf170a5d432622e847aa18f0eb41d58cf6a18b1aa478750c389da43062ad869ca17f33fc0a58ce4a17b050c0a88df09ff703b406f8cfc86b70f4c1b78ffb06b542e612b90b8a177014c09550b9812e15cc7e950b7835603e40b350b59faa025a859c6590d5940b6022902c9f5301647d450b1838a09647e950af85460c1426f80a104f5173e141829f0b9e3f4a138c27704f6065413850ad85620bd2855c45b08f104be31a865e825304bc00d8128a153146435650a7896a14d2852c51b0d21428e07183eca1430cc41b1509f8b56060284ec6230ced426e160850108f5426628e8690a12f1a442ad84f2a12b0aa42fa82bca12718fc35650918c72198423b84ff080d423e3538651098d42361fc8412a1171a4433884c8a113195422850878c7e1a7c296508580fe020c83b83f31043192c405c63b08111fde34c840909f614b23f1c46708ca00ca3e7c5170ab1145628a880a8f5b19c434847798b5614ea317c51d0d4e0aac2fd82f08a2b1fdc3e7862f00fe020c3bc85490a2a148c35387e30c8e41da3bcc07f01061eb4221864f0d5a14743bc47ad80fe020427b85030d4e17ec17882ff0f59206612282f48f9f1fdc03f808308821934327862b0d5a1cb428d87cf088e1f8a3a4c2ab05e119ee0e7824a8c5f19ec317872d0f9e135c26d882120fe2062396c08300fa41f2317c083010218ac317881909aa208426484f50d2118be31785e100fa020483f882109b21cb43a4507f8106020483c467b810601f433d86710c5a41fc26d881921071464348472d84c607b439650818d5214b283fc7cf20fb0f7c1da507b853606c4192507988ba132283bc3f3088541d604280df018d41ce00d81fa9ed7112c7b58307018e02140cf43c58a8a151c1e24505892619ac282507180a60802837c3571ff73fec037506d81da031a835c287061d15fe2908200862f0a1c18b857ea0d30124055506789be0f32832c0d100860ec404d503d89aa40f2831c03b00dd41860e9866e88df11c423744a5894a144a82fc4730a2541762248548866b40440cc4333866a0ccc289505b8c3e0d527e2c08105160bac7e2431d832a0c742a45059825611240cf505787f21042813c26f204d3f8e0e18fe320ab3e841064fbf9f7e0842829c3190a9141467ea8098a09f135c269504d81ce3f9a825c4630909412614982a486270bac1895047888e1522822c2eb035a059a821c3f91f15410622783e4a07f0cac1aa503d88c6134a7dfcfbf06b540ee2c3856ea07307fc81bc4810a2540d61d880989e6b03a479a5033888e1052818c44f036d09ce0e9820084e309cc1388548a05f17ec35345818aee16042af861f00de001c1aa502d880a047200ac589002940ae7d08f989e8f013479c45d19e8e1742814c32b06ad409e1e180ac84f306ac07c813484eb09e42a28274a04b135c2a45023805a080a810c64708793f5e7eb806ca03f0404289500389b209ea7f7c0ed037d3fae2fb85ea9fd303947f3c04b1e713ec63568fa58cb211427b2c62d0d593d4e1f9833f080d178e7d785e3053d3d3607d901a9e8f16f47cc46b5828e3ec2359c59102751ac607c813a8ba7174c302830e8b7301f42dc46af87ea3d92355c0651e8d15561ea85548a9b01742a645a38516168a11fc081047d1a9606b8fee8d470a347f5469b889206fa349c0531ea51a1e03290028cfb069c7d2467987a63f9a339c07d1fd119be02981fa8cc70de47a6406f80ae01ba035c05700d501c602b807080db015c036447b8a3211ea0b3c07f02cd083602d820c813701f404d416980fe05a21acc05d06b10d5e02e8356812f01f404b439d81060e721aac05d06a90d6e02e835a8423016c108421380b6084a107c05b041d04ee02c813a826f016409b413980b204e2099c05902650e6e041839a813301f404c42c18a3a0b0215fc51d057d0b0e28e82c28817146c205440f8a36103a206c51b0819102628d8408857b147415e424181020902297c5170a5d14ce28b8532880f146c203447d8a3211f223bc51908ed11e628c847880e70184039465b8d3619ba2fcc69b0bf1171e34d85c68c471a6c33145d98d5617622dac6930b69161e34985868aef1a8c2bb454b8d46152a305c6a30c4517fe30585fe8beb182c2fa45e18c1617822e5c60b0b9516ae30585aa8b3b182c2ce46598cb61962327c65b0c9d18fe32d863e8c5b196c31645a98cb616a2338c6870cf119ae34386708c571a1c31546658d0e19922a9c6b50aa5194635a86728c6b1ad433546098c1218d2309c6090c2516de32885b68c8b19f432245b38cfa16ca2a7c6a50a9d183e352860e8a771acc29d46ad8d6214ea348c6af0a751a2e356853a8a0b1a4428245538d16141200ac5530029153e2a780148a97152c00a501d85d606b4145830e9f33016c7cc4fb181f201647d8501b80a6) (ReplayFast.packedGroup 6 0xabc047815501160224379874d0e86200417887d501220c2c4124091811e1bcc0aa86bd055e1d0c17887d510021d3435c808b010a01ec00c80890052021c81e881f0f0a080c0f88e191a663a14738816302ca024c0488235046e0e42178c08b010a111c178835110490bc63a691090476111c40085230d220bc42ee81610e0a0c1c2a4832109b60a6c3c2881f03e209723a1c08f0de61d3435e82af0fda146c3a187550d2219c43c6882504761e4441184c508b2117440f84db017a1e5487c83ee8f2b022c04283c88f2314a422f8f1c8f1b022c04484d709a611642348f1d0a52208a3aac3f310011d0e05e83ed02aa023c379874d102e1f543f6808b01120f7c3a18825207a207c1a38edc8e8708ec76247418412141239cc3dd09d51bce0aa8f328daf1b5c68783ab1a151b5e1d683af1bf11b2e1f0902e8d870aec28946bd811e055479987a08b3742cc229408f811e437c3ca435189ae0f32186c34708ed0c2e11d83951d850bbe31f840684e302140138019010e04ac0d0408f811e0bbc1858517061a09c435e430d8a2e0214043830708920684087853b0ab217d434b8f2d1f921b1a185c2ef21de166a177c6f3060e0bba047c155011e1e440b08175017a021c68b86ca811f1ce4361851702aa443404785590d2e0c2c1a88f0f1022058418644918a8610421a8d10d02aa1b0c39c830b0a2e023c35386350a4e1b5c0b083f908420d4427187f908b6124236bd10d02aa1b0c39c830b011e0c3636182af05e211d488680c3010a0064014808709c608840ff87548617145c047830b0dae38ca185c6a70ca208ec176c45d0989023e29385170116021403d8089010e1ab42ac86590d2e3cb4296808f0dae40f43ef83f90fea3e2c0b087cd012a3452047c2af04760bb47178de91a863b0c186830b011e05e47d583d108a91b5e0ba8085010e1f941fc86d71f161e3468a473982aa109404280871aaa1b32361c7390d861d0239bc517084a4202376c3b107563542361c73902aa1d0c36184490dd91b0e3a186c30e6e1bb637681610dda1b0c05e80870e8e345e0df81b31c0d1cde28b8085010e0c1c0d08747021e3cb439b86970bda3f223a0c7370d860abc3a0842d022e0afc2f9863f08120fcc3a14d03857e17d4350852c8ff70214044827b04ea137487d47f78a4e3c623ebc6650be11f4e1548111057d1eae15482be8f37149c297475185523e02177c5170ea20bbc365478d812a1f4a1c9cd7d02f233aa1c8c39107263eb23aac75504b2374470d47559a06344c1648d168e43427c29d47118a4e14943cd46ff8bde3f1a0aac15505c91b5e3fd86fe8d9b145c21286ad0d1618fc3fb459b8a2e1b5c3c687dd04e31aa47964155a21a030c05e808b010a006404480290a3e3ce410c8155060e416418f859b0d9a1d54388827103f61cdc39081ed0eea40f43bf823b0f561524225875b0ed20e546a2825b1d751eae3b780bd0112136c3ad83ed07be0a7475e472181121c82138c31f060e02243d582708d9b0c1c82c831f010a021c36684490342043c3d247ab803200a488884dd04011e9615486fb8df60afa392c39509851c8670a872105d639a464c82271cf51c867398ddb0592398a36dc51d0d151b360428027003202240148087025606842a1827b03f61b3439287d70db61d0c08b81eb1ac2363c1648d948d9b0aa439086cd0f4a1eac3c3c117057e444c37c472185521bec7e482bd0e42045c36081eb0d851c8639081eb0e811bee28e85ee8df3109c37ac3f30811166e3c386cb0ea21474177c2ab1e7e0214043810f022e0684224878c82ab05540138019024a42320aac0270032049405e8f39221a022404382cd02aa1e1c36587510f1a0aac15f85f30c7e446c177911707e61e42177c0bd037d0b3616682ef0d8e046436b42ef822604443b142cd8d7a1bc408b86f882ab05540138019024a030c0148219221a02f437c81bf0dae02f400c8f39010a021c6ae859b0292051c6324155804e006409280c30052086405e8f39221a022404382ef0dea1af437882af057e17ac2f985f70c7e05542cd82cd1896052420483f30df50b36157814702a6359416684fb0811166e6bf8d5f0592360a0aac2af0de20afc2f9859b0d7a009c00c8125017a3ce404480870362055488c911a85df009c00c812505de43ca88cd11902960b246d6415582aa316c1648c52a22f10240a4814b189d43ce36680bd0f5606fc88b42ef804e006409280c30052086405e8f39221a021404382ef037e35748798161222e1fc2879c087189a052c8794d5d9aba33940bc8d5ea23735946b5511998b6052c6de4d659aca0bac6ae42ef855e021c36386db057e05842f58d5d1ae217ec16482eea22f109c0d98d8ca22b102415f91138bea190282cc085004e00640439059033138560428089010e344470a82571c2d444618380850112021c13a827d063e150c0cf510f8bde0af26e8ce1305923742886c027027d442e24c8512a21314743c2510787ae40be3488bd78ab613aa178c089010e0bc45eb902ea20b0c140428019011200a47a791038afe09f2342c6850d21440634890ff8cca11da87ec4610a2543ee00c8029040143e62588484a1ef1eb426247fb82c21fea87ac45d08f143ce04280871af638440be8d20a1e31a7c7874ed585563cfa763c03700da3f5433948118fae))) (q (ReplayFast.packedGroup 6 0x2fc02f87d908523cb466983671e553cb679286cf10261f642148eed06d60dbc7964eed9e4a1b3c4098365017e019402f87bf0fb210a466c8ef506ea3bb281dc4fd057d40ce78083791e053eae30d86191e9215ec0048134845b17c42e4822c9e570fbc66f4f259e4a0d9405f83ef1e5532fe2868420996732fc6594f2b87c21b3c02f8f2b19bd3e7625f84bd08c2122a7c0c45b08ed3cfe1468fec9e4b3c941b8836b07c23cb61b280bf07de3be2792c3e106ca1b3c7928f2b885e108c3df87e89e4b02fc0328eed87de3bfa705c5ed058534ae1b58edc998705f46614d1b9a36382c0bd8d2a9a3705f40bb8d1a9db30fe48194e6389be029c1e74e0783563eaa6ffc6971bf717b415e4c37986e313c61a8dbf82f2313261bcc37187205ec63b4c3782fa05dc61b4cc3813240ec08e47e18e2e330a3e4c013000a41ba3c5c34b0c1e15823c4c36f06ea36fa3a7cc5f06ce317238bc36f06ea3b62383c55f0c2a0d5229cc2e30a711b8e10086df89ba1522367c5350e2e3dfc3a78dfb0f161b8c031806100be008400b86df0d9e1e243838e071bca050c3f091188dbf3dfc3c584b509661c1c73186de8e0f1c5c3a7878b00c6005c0118f3304021f243838e6d063e08a474c47c9844a089c6ff831f1d011c5e6fd86e307ae019402f83850e2d1e5e08b840e8e9f37ec3c5853500be008400b874f0d7e1c343df812b0e3a045c632474f9efe018c02f8cb100c231d400b80230f9208046518ccb05921d3c0f787969bf7017c3c586e300ca37ec66c836719a537ee7bf806500c601841b78dfb1d6a3c94776806905921c4a792c3e10db91e2e371878b07ae019402f83849c0f12bc3e483e11c0d3a5e2b28645087139ae73582291d2d3c76032806108413b161548ec383de3a1275ecf4121551f2625784b50f913aee111822519793a168558e7b8fae0af2723c4eb1f4a1a223c5ce470f7e1e2a723c6dd0d9e1efc21186d49bff018402f8ddf9bbe328c0a38e4698df089c0a88d928e5331bc0a28c568e0f018c030805f196237940a38e528dc73ccc031806100be008400b82e30a6a1c1c3718cb11d6e379439486df028636b43f0c7bf02551ca605f8dfe8dbf1b1435f8063002e008c10086df03de39b2371c06500c2008400b84210f7e0fc409587290dba1b5421186cf096612d4371472980c6018402f872918d605446b1472980c6017c0a5814518a51b8e35f86c90d8a1b7c371851d055207bc22d90ab0a523e72383c5351e660b8c38387290f7f019403083f908411ca639484b30f161b7436a84230d9d1e2e3c5842b084e1f023c5c7d908621efa394ce630e52381c21387e104121e2a703c79304122022394c727084e1c72383c05f0e0e1ca466f4dff896a0fba394c06100be031405f80650042005c210853507f204ac63286f70e5213a41f684d71e4d1ca605f8e7a8e0f3ccc171806500c2008400b87071bfe108429a83f9025637340a18e63096612bc70347079e661c1c17180bf00ca01840108017084214d41fc812b1ada1ca47318e7b89660fba394c061029a375c18f90bd044e1c3408b871c8e0f02fc1f7853505c602fc03280610042005c01184b3096a398c10083ed0286051c2109043025636346ce81bf0e52089479587069ce7183c1a44e638d7e398c3644e71998e05246384e69828231c26c0cd81028e05346b44d819b02050c6ea4cbf844632fa731c2090dc51dc617f83248def1bdc3b84e33a2263f22717c06300c20ac41704e1b844e089473c47c98f1208243e44e078d9e1b7436f8e070da9386626e848c9c2b11842564e078e2242226fcc06300c20b7a6f4c541220537460d4906a9b073e8c09c454d8a9a083a0efc50d0a22077a6b2c10901fe06726aec2b11aab0c0417b4d4586560da41aa4d4382560494699c44908210d5e1ab80b9041d3456024893887370f441d5839b06921844312416789464352007c2eb04ae34cc0b38003001e3452699c5a51f6617542b8823f000a025a68bc3031e49345614190b88d6306ac3584d0f8512084a685c1af027524e606e8074903f014c245481b8a26133419c83a490231a4433884c28ff319c432647f585fe42b23f2c7e50fea20d408b89388feb044408c88be8fcb21e4484811314d51dc635d86d502321b1237bc7710dde045c37b4771822604443af47298fca1ca40f587708fcb07c40f6870c8fbf018c10d8029018d1f3634b866108ed1e8615781610d1d1e661fc85128f2b012c03b4641897214d2205c3450c82102c27f850308f61f5c15f46418c7a190433285f521351e3628082c08eab0d143a1c45d08ed1cce27d84fd22291cae1a084768e23108c1a290908e0b118487c46ff88be130a379c30909be029c13d46bd83c21ae628e86fe861732a474f836b1d410bc60aa8f330186022c04482f1096e40f427442f1811e0c14045808501120c2c1788391207a1364269872b04f609f422c829b03c213b41a884788723030c27442f18e22023c18280c305e214bc34b866109d2022c0428089207a1364269881b04fa11640f0847885e3030c0148219011e0c140aa82f109d2022c0428089207a13643cc827b04fa0a6c0f084ed21560d4631186828617030c014821902aa208c3d0873305e30824754423788c208d61af84ac84073dbc15e408f811e024e37990e08123145c354408f8d7a) (q (ReplayFast.packedGroup 6 0x470e26d848aa38306cc2cd4dfb9e321a5c2808dfaa37f13f473d51bd83e242528ddc10f082d46e60d9817ea36f14743bc51b583e207bc4ac51ab83e246aa8d9c1f103de257a8d8c0e1015146be47d82f492af07c44ab4a21944207ac4e051ad83d626fa6ffc4fd1bfd46ae28e9094a353147c1588512a34f3dbc69851a58a3a15628d1c51d156a46344f351a185620bf2865d0cb0e850bbe17787428eab0d143aa82ef85de199a8cfcf410e8546761a38345161d466e08b8408a32717d48c9519987e6439a8cbc347212146567b7919389fa0af2399c1170e654646016824aa31f1094561518d83e245628c5c0df015146260f589b0881710ac205515fa2be199a8c3c2b10fea0b8c47d82d8a30b07ac4da46958c6a1a528c1c45b0a4a3c622a9c2a90a52154a8c0c1ef12a945fe3eb82c2a1cf146c873517d9592398c512517b822e20c28bcc08d030545de292852e9cc707c4698c2a905790ede1a3851b0d5a1a2c731862d0c460edc12c8d309f6b3ed429d517583e20b0a84ad0950a7545ce17f917185620bda8b7c53b012a16ac0c1516d884a45ae08c8732a2d301440555167855245728b2c7d70581458633386690bea18fc8b082c09e571094399c7331e55458e35685ef057e18fc8b0c5030819457e31f840ea2bb078415e515b8a3a4202849d093081d456622e91579e8211e2408c45d10212a5e7e482bf05522a5a8aac1b32165454e8a98b29086a233a8a9c42f086622aa32bc4530cae14b28a8c305211d453e3118742a29b145c28c8a88a2973e74246514981d201d23a4c15b0e91451e2128de8a28b00bc00f812a87cf0f9c0635143822e0afa298c1170a614506328867e86730ce41d3513f8a3a3b5289ec40d0e1318fc33344f7852e44f2221c70909ea13dc26487f908851c26353908b0c8e1c2289ec25100620e9a89dc42508522cb289cc10302d93cae29686970bda18e479551378a0610226ffcdff0a6540ee2ac868b0d2e3dbc81d852ea203116c880506f895e41ba89ac67522671a04275513188ba1762894c0330572449e2008512a23b0fcc83b8637080d42f609e810d88020432329c6470ca5427e00f8200a11f147c2a4507f8cae14ca7bbc7491eee3f1a81ac1f90915409e08c853b211617d428082bea02b145c28d8a709f8b07bc7a14fbb822e04644194f6d8846109459c4f65a2260b0a796c1d5052a0942795c4090a060afa731c45d21151c8628d81190e4137a63548532903b108c2128a56901f1094213887e801f0a1c0074805835a3f1208fc045023d1fbe29e8de887370cb41cd47db81a640521adc0d706b51f461458fba8aab035c2aa47cb8a1e44a23d6c4d922391e6607b909e8137010404d477d9e563cb23b9c5230f311db60689034847f0a2c11f41d783ae449a3acc03f21791d2e2258e628e8b040c09f473b81c6409a343c0e70d0d19ce06586728e6b0bfc17b472d899e3db2384c4ff088519de03f80810e91177e14b80c684c70f7c228425f84be14747b2825f0e1219dc39686770a86020c03e8081101e136426a8745100a07c413185db0bae177c7b786470c5a0edc1a387db0e6a105408782c28e6b01fc04183f108861fba38cc4af0a691c3e0e682188e13147438446778a3a020c040867709aa136c84787d084c33c5413046778cee14743e584d7103a1c263d691348cef1c3c38484d909be1f4483f845d0cee188c2ec87188e1f020403e81f104c6178428e853a8e131cec26b874b20fe117433b86230e1217660f7847884bf097c387875909be1762387c7350e1e1dcc12f808300fa0ed4313865120fe1df426c85d88e6b1c3c3b987350eb20f7c3b647358a32020c04084d7211e1df2387c25f09ba176639a829d0e1d097e3879131010601f4040913309da131c39a86810efa176426a877303da097a89ac0830102131a899c4dd09b21dcc3be907f226319d434084eca25f07b4855512d8522087a08fc405023d44ae016801b040144a617b82fd06023db2893c2d1043944960e6821ca1930e8481e50c188c613542434f2589e64304299454d81aa1532708c32b06b11f2614b84d109d115363e4854c9a1f0724687412d80a604b2698c347219134866908d311c21198e7928ce10cc6338a819ca51162e04644964f259e4a40ca891c347068a2642890c10b1f1d24e60248383127141a60e1828d04193d9e06e90689cff11b40194e6b893e0d8a47dc1d51ecd23c673582271cfd238647088f111ea07bc47d48f183d607b448448e191c223c40f888e2a23f06240b6511d848a09da88dc1d90522086a88bc3730762010c06883d30656351430b86190c1e18cc1a4842707c9445603f80f903563eb2888c32b07a641942b7861906a91f36292845b0f9a14ba36ec6dd084a1b3c373510d8896068a2dac56f0b6a07d2884c1870155440e1f98406a16742cc22b50f9834e43e2690c17d02ee348287cc0d91f5143ce0d390ef81ea04d20c9c1930a9139fe1128e7ea1c3034c0dd50bd82fa033404c50b98892105a84fc03f02f60472661c03f019a330a84dc2c90cf9026e12d809aa0df1184242506b838608327f1c30302d93ed62fa82c29e5b3bdc1bb8f029e570dac1b88efc9e4b0dc41b78f049a8338ac0bc8d409ddb0a247da4cdd844a3f8a66dccdb06d23352623ccdd075e311a3ecc7bf1dda3c94367881306ca) (ReplayFast.packedGroup 6 0x192e325864d0d3219c429784f909893c8e1ff835d06753c4e14e84ec96b30ffc2894b4f8c8e10fa568c51d164a2abe1ed8fb095470cfc1ed84231ef6440a510c64b0c76440a399c0150a6a005439991d523a212bc28e830323de056c2748293064a06c451083df1ef1288625a851d0ab21ab47bc86810c9e479c1f090cd16091d8e1ca84408e67005418185210fce47bc0ad853523a2475418184af09d20a5c17a82a70a1e147429d87630bea2a8c15e8a21240e0fcc3994aa3956647b41f98abc8fcf0c0c1588f9f215a1cb4909467f8c6a19fa3b1ca23169e270c14e84b5212e0f7459647338df6045c46343f7822e1bea1a1c29d12e900568e891d5002a0fdc52d8a6714e629ec212834314663c3c34f83df1f49101e34e866b09250fde8ea801507ee29c41f98a8f23a229941ca90151e410fde8e8801523aa40541fb8343080e1ccc1f984250ec60e5421e86490f2319541314763884a0c0c3ad8a2f1ee6149c0ad852d8a5a1a5c32490cc8e670c0c3b18a591ee60e540ad83df23f610cc4394407860629bc3bf8a6307e610947b9815b07be1144329843e87ef475453483f315023c8c52e4239822e1be200ad1d1002a101c11c851d143a1a2c7b78343158234c40f589bc87eb0a6410c43b586be0e2a11cc2390a3a0ed4551851d0d5a193c1f983f50d163dbc1fb87911e462d6423084b123b10fde1f98f23155d0fd615382a91532476c55743b5847214743458f6f14562a8c5684239a3aa1474356862d06ca11d45b48b730fce285c3f58b43072a0f7c1d983b500861ccc27f83f507ee422c1a682391ec11cce7918b72880f101c39991c523aa1474506868b1ede0d0c55882a9057a07ac4d64733a3aa2d744638443885a1cca203d1d10886101a2a5c54b0c1a0d2a221d1c508852a8e181917102b6484254cc30305ed110e54c83f30a3a3c8c28e868b1ede281c1a1844295331474345869906861e6c5634443a3c22aaa203d1d5080e0d0c54c84428f33192433a879895330e5428e86ad0d4e193c3288799887a13fc261423588c212c411a44438a3a285455c82a90d163dbc8c282bc880f475428e8a030d163dbc1a18aa705520af40f5899e86870c0c8a3433d94ba293c5398a81067e0fcc1ca91030c6e10f200ad1d1002a475440e8f130686101c5328a5714e229ec54783f3072a0cf2203c01523a247547898343103a40542038443218a28ca221d01508861e648628a2c8f330fcc19f833d22060e5431f90f11471110e8628a2e880f00548ea8f13103a40543548f0f14610d0e40e8a5d149e28d45418a69068629ca00acf1323a2005219ec33f07b6101c1d9862b0c79005600a833d0a3a110c2ac8655242a14741f9879915323c8c7b64a9987e614748cc833f1e462ce23ccc51d0ab2195458884231e0e1142221c51d084a110c3cc85590d2e3c3c212851d153a1ab419f863f080e13ec8ad479988860fcc212851d2332471c19f8f231545110e212851d0d5a471c32c8f8315310d0e19f8527210d0cf68f1851d1ea610a489d8b09163e07961f98f22802b4754887851d0d5a18b48e48abb16c22c745b987e7142e1fac5a182a907b60e541d983b506860cf485984310a3a14ec2fa86fb057a079412c844301ee00543cc50b396c214743568b4316e60e5431683b5011a2aec154853b0bea42cc0d88d310df60964087844302b606628e4d1c90a3a156434b9217085e1e6c54d52178a3a1ab432c91c715360f6c22851c9954e4724582510f8a3a2da45598fcd8a4e3f32843d08722053d4e28e86ad0c7e471c5558a9f1ea62af2789d1d11e26475440e901505620c0c8b8815b2412484453d86a9221d484678f90cca41329645258a6714de47fc53451d7891600742a19208a21f296c526833f1f0e439c9088a769e27474488791d523ae1474181917102b61ab432786591e26433490acb49164e0f6c21184509e272d449028b7b1e262e32904c19d0342037c05651e396a22cbc5c6833f23c5475e1818b6116e62d0c1ca917123ae42b28a3c7f505623e7c20d829721fa13a2887d10f0a3a451c28e92091bd1443e8ea910ea427106c289521187e243f629090fca41b4834901520f884a4826214842d1151443e907851723ee4824887520f89fa4372906c42708562cba905c29d04b94826903842f132607ac4fc5207935e07ac507520596f60fcc5b4481d903a295c541842314e12076902881d085e292a902ca4f085229a2901c8d51162108c46251f3a3e60bd2900c3df07c229228ffc39507b647ea8fec45f098947ee2288653088147e61ef84ea840b0bd4192828f040947de28b8de8a3eb021c04482f8a3c7478c5bd51f3856e0ae401951f1810e02140d051ef85f202247b951af851e092a510c2a90a3a14ec3c885f5057a078424484af14413dce7b9829705f13e7e15891af05c106de17a872d0a25047608e8f9f036d47b655e8aab0d4e191c78951eb87be3ec28f4c3df08623ec28f1c51d16a2478c59751e7896a13ac1f08b06a3cb06f419251e38d220e5431583dd076543b68768324a3c30aa44d191df83d60af28eec46106c5476e0ad8f12a3b3457424451d782b608cc22151d58892415a8e9c4db0e09474629084db1a2d473e0e981faa39b056c8b84dff9bfe438a568cad11396472e0f58d30a39310bc8e3c52722b54716212851d1bd1)))) (q (q (ReplayFast.packedGroup 6 0x39fe7668ef105d638e219ed20d24060cf45b44df58452088c6544ccb99923b3c1138ea89973100415a8512969f11247868033024210525a0cdf50286332a58fce951c3632e207fc0ff203d2c1e28d8fb09573112c833433b87fe0cea558c2ab05522a52554c513144704142104a1583922012506c3dd212d0f6e1ed833f140b108c77c4861941a091423184d909a6218404583a1004a2812506c52109b23ca2502c4e5018d2186184809d054609ea3fcc873086a292a3fbc13f08411326119838f09911e6622e84c28ebb0d1c3ae476183e2460231bc63704c91d761a28b108e7f0d1c1a28b068e7b0a5c17a472da1be2b0a296c4490829110628c859a84070a9c37d416b89861fe4220401582d61124101850b002a0c0c2a4904309c111ae8df84788767144c2358e7e84070c0c0b5852307f206da0f3c29d046105ae0f3801502d6080c5b18a7d0a2e0c0c5ba83f307661cb456143b3802a145c1d98a1e82d7080c0f38015060647bc0ad873d02d6145c296852724222afa296c4250a5a456c53a473d802a079c1018517142229ac3458f6f02d62ad48c48d308407079c101801516de00541018a891712146c356863f16fe1a3e11c88da83cf0c0c28c81e70e7a1cfc8f7815b02d61d7451189d7143227ac22e83f30a4e1a3a3aec1e90eb91a3e154868e8ebb2a048d58ac68e7f1cf40f38b67141e1174534816b03e21fdc559473d83ce080c5bd920504060c0c54185190d163dbc8be872da2e2056c31dc6ad0c9e10fa0f3c1e70c76109428c8de88c77079c28c82030e5a277c50e868b0c7608e4434472d83ce1cb41f9830323de056c21f864f21511cb610181e91705081632390cc83d314642ac86a722b21a0432884ed04aa0bb20f3c015060628148f7815b02d6079c4f38a150e7e1cf44e98a0d0a4e11747af852f21963c6434b804703d21e6443083950d5d079e0f38aa882d70c0c8f7816b010e1fd471782b11f3e0a5c396841b0496031c289801d037a14fc09582050345079e29391ab14ce1d743b08f5f14de14643568811233e45643278395008e079c357843e955328c48d18ab88fcf1f9c2994a058a32080c50b8b73231a29c2430c649087d1f9e78b90f48ec72d3c2f54709a3ca031a2e5c6690b963c221dbd0210cbd0ece154868b1ede477c4df42038a3e1f9c10183b3002a2b0c1db8b63089229f415491bb0df50ede10183b3002a287c28d868b1ede29f48d68d3084070ecc28c820314462a040f89187212a2b1a101d187076e11741d98015060647bc0ad8a05040628645038a0f072a1c22101c5190d4e1a2c10188610ec5102e29a84b314fd0ede8c38303076647bc0ad816b027e2aa45a0840b13ae286443189fd141e045c1a283f3076d102e20582038a321a9c3458647087e140c1f98a6903e2080a205ca73118e2c7c5ae81f1022e102a3b1ca730ec62972430cf6f15623c7c0f889e910c23d0615491429e3f3dbc10182c30552045c4444ab1941a3c7c558495783de255a78fc1f1234d39ee0ad819c96bf014c8114b478d161bec31d91368faf050c6f8464d83de1f5a31bc5e10cd10ece28f801506061f9c1d991ef02b605ac09f8aa91682193428e8637168e0f842ac8f790d0206c48764b4791562c845508733162d18de31b83e1155f13ac3aad1a50d0118de3aa885b13f627e408b90cd0c6e1be23aac1f10a3a1d54356868b0c9e10fc28182028eab229c54e908b16251936181875514a229d453583e10c9a43323aacaaf0eaa274a5a0c44b20ad2abe55783e109d61a0434486610cb21144218887d21ea2b460f6883c955f14645268f1f0896433482b8a4a9553112c1818535096613a414b829305ea0c94288818708420df47ab83c68faf34c43eb90f4954f39ec87a4a798d163dbc311865d857a140423c459d8b3a19723aac9dd13aa273c1f9875513b1288607281a291871c4489942ef868a0fcc17748b99e8244ba3a1c45f092714a410484928e1341dc313c7f909850ede20687090e850ece28f87e7002a0c0c7c191ef02b628141d983b70a3a189c45c8b1b23d2230a45cc62720f62b445518a21233a2cca313cb55168e22e45a083f3084e467487343b794aa29e45318aa314dd0ece1d983b70c4e2a9c45f8b3d16be10c48ff4aa78a3a108c55790b31689189e28e8b0b16421d8c35343b794d6297c5288aa314e90ece28c83b715523d4c55383db06820ecc50691bd15610ece1ca87630c4e0eca553c519154e46f45014aa98a322c4c58283951021281628f90c4876f14641db8423068a28848438aaf0a322aa48de8a04a10f108c28c8aaf14b5288651090cc876f146488f913b076e229c4fd811703e23ed21dbc347072a44741db9086a2774844583511f949229344378347072a109c88e510f8a32467a878c3950765431622484e10a9142ce45a87331559422e08b87a4a10f109c42d507b8846109c4574fa581ca01e23aac4230ea93e0e28f8015060647bc0b58535096613a427082930a92447c1924f7b8a3246327b9c51922b11d8e32387629edb06740cf8e47809e04aa399c2a90f0d00568e88014867b10c458e4015a3aa1ccc18180151c8e29a48538877067a3d862158a4e9c8f47bc0ad90a71c8e3d4e4398a4b08624822723d0a7240219348668875084e391a326c64d0c92156c32a84ef20f6115234cc3370749) (q (ReplayFast.packedGroup 6 0x21fc29188c5080a148446d8fc510a51f3628f85230f9a21cc40788768f9b148c91e87cd1966211a384d11f0e111f362128405247a20cc3e688d0a47b1484291923b917e109446752399066234291bc2450fe948d628f842d022e044c4875233838648c6142820ea45f1854306522d86fa3092915c1af21dd48a606b913a8a13142406352278a3e109c08b8a82a44b2d9421988c0a447147c2918a71118a044449e5221884a10b446851f1927a045c48742cd821e14fc2a0852323e20b3278ec839127a109c4a245098a123c7290fc8dd022e2a32404c045101105ae1ca816aa43b0d7c25f521b888e428a90ccfcb1ea5234e17f88d29d370bcc78881b6944718d42f548d3a10e41da419c4e311a63a6c4458833119e212c326887685db0a6c17644998932127c2898a230fed4176291830920b93a6e41988cf10963a6c43b921909c6234a90cc833119e117487a865f0cd219442fa8fc711320bfc85682330989485e0f690f49f7707c42354f27809e02c274dc1ef10ed32ce0f7846a906720cc46a8cb30d0b145c3424833906614d2659c84b08c220cc14e918910c520ce25884af1152212c46a8e9b196614cc34b869d0c72156c419921b0e7222ca419c4af11aa12c465985330d3a156c454883311660f74279483390660fc425788d5109612c474d8cb30a661a5c31c8f2710ee0fe445e8fbb081120ce25788d5109611842588e9b196614cc34b86390bda148428982a7242e22cc90c8447106622f290ccf4f10c6477c43b48338896231c90c8832a437148414e88631e9e3ca42238833117a231c90cc3f30812046443b5217895e23542588cb30a661a742ad8739115132ce454920f196622f47c588b307ba13ac2ad909910ed3a6e454854309ba136c43188b3053a0f74792920f1966104445e4cb388520fe445e4ca59d3632cc6524e9b9d36089c1128e829d3739bc1148e9aa42b150c2a2819ea0e3073483845e79ce208a42f3411d81ea069c08e4f9f8a86151c13d45d38892174a23bc0491f3d0ede1f9845d068e11dc1ca83b6a4270914906c2f9215342a417a52098a361474439520789b61232901c089052e41b2689c17d02ee344a3c5c03d065a0ebc3c591ff819601ba8fdc29704a147b6119815b05d60be45754e098a36156268ccd1902f605dc6944d199a3205f47044d759aea33e28f4d1e319d935ee67f8d7b02f236328f3cd7302f236126bacd8702f235d28f1cd7102f235fa8f0c9c712ea07c44af51db83d607b454451bfa37e28dc0f589eca37f07bc0f689cc8b6b010412d85b5013539c601d91be9be739c40a981471be544de1139136a3b300b409251d181fe04928e4c307033d471e0ee824883ab0754250821a8bcf179c14f51c58a5612fa8dfc22900d510de21b8564a37b0a342bb44378c8a10da8ddc03700d946ae04a8868a34f3fdc3fa82e4a347184c2ba518d809a08040fd918989ba1212818c0db2061461e23084af090d46160ea8295043146064618107027d45f6025812aa0830db48204dfb8532087a235cdfb09f211aa6fdcdfb0a5d44d689a8863084a217a8acca17144a109c4345135886610b450750a389ae423a7e9c3dd06823c36275835108ed174e786841085d3100421041cb85d2072c2e98fd285db1174332867105da11e2804d13509853f5e1dd90a28a9b0a142a64193832a064a7b4c18b02d9230e0ec821c8e17022404282750e15204e1e98d44901b0f54197835490130cac1b484050691200e1f088c28fb318e431047c181aa01ba187c28d061d1ea608c87aa8f27034c7eb476b88923da232bc4250cad1c9e3b5872685db0bb40f0823304ed1dae404876b0fb21f04367881322b212c440181ef22fa203422e90f5201219a429385f50f263f1c71787a8a2fb138c4044819860220628acc80900ca018c8ac84ac901345f440988090fb21f043b590a71006116c0f785d90cd217d47e387a91c5e34c43c9517d9012456e29290dca2b301940308cbea29b0b842888420a28f12ac78450f3828243ca55cc0a71571450e26f903489ef134427b47ad86021eb204dc0cf01353e0e26e8f82a23314748a64fb780b23eda7d5c14322310c5e0d4831698df01647d543c9844a31ba1e3c3c90a860f1a89dc375007a01b289bc5bf0aca01ac002820ea127146c84951338a32156288fc2a30542031a88ec04b00e943b608c8fc8a1973e14862cf711f9142ce14b873d05f242a6084816ca12b044468145a787e6044c20485a71f09421e190907b8526434a83bc2ff064541ce6dd8cc7028637ca811c27f04fa0a8412843cd810a022c1e650218efa338a80fc13d06c6108280ac13d05b93f6e28882da9f3f0374056400f819e003a7c1c46703ee121a75fc2b51f1d39d67488ce3044a3ae2734c23b04b936066c08c871cd231626a5c08701120bea6a3cd471d7e352c12c8e809a8f39d412a825b1a8d39d669d82571ce93d7e14782488edb010c3b64d6d805a41ca63acc751b1a31940a38d6c9baf26bc1048b6498eb3c6463a814d1bad3c660a08143191d386e78c89de866f0cdc1d04dbd8a3a40523e8c0f7208a3f6c3e84b41968236f264bc03900d92c7e58f8c971c36399a7a9c1eb04553c7e0f58fc69e33291c11d8a8e9beb0acc78c4b1f9bea2c7a78cc2b500653c2614c821a9d9f3b3c452843316293b3e21684251151) (ReplayFast.packedGroup 6 0x33ec964848f1dda33bc26892c2a59313a4266c4cd0a254b1e5d984a525160d8a962c021004e032406352c384a2355412552bfa4d24afa960cbb30a26127468052bf805a086295ed2b505024aee016929aa573129c28952b79aaa23ec17e52b599da4ace1468cf4a563442c6805299896e340218acce9034e0b1406480bd19e20a64033814701e233d494a83151a02180c250856321aa4a62955d28d21b5000e0d7814700063e8c33cd29f255601b2001c1af000e000c01d813319d6165c86c861f091e19e42558cf8a4c733d40d492628f83089c3e052ad81160f5c14992850709499e30f8cf724ce204c67c52679a02113c0d8929f070230d467b8153227615942d9926703754a1e14980c6a4c70c7c674525381a6054c0364805891e20146768291225a0a94182925309ba12dc1718cf2900b498c61a848f07a64a7c02e829309d2130467a92751fee031c6778087039220146735275851a018467281af059233cc18f8ce9028e0c5430186050b2249d405d5263a4de33a4637d28705264a123ddcc6f06a91a1e07480788c634ab400f8d011e6a0cc600f868719e207549378ce901b20cc467d808319ee33f41e38dcb07a233fc227837307ca1eec31892630aed4abe93b8ceca55b39ac68052ab86f233fa954d13b19ed4a7e06b80db253d4a9e00f8074a54b0d9c81f52a383ba0942950c0d901aa4a7e674926f186925466778ceb19e209d412a8950a53b052467f529ba51a086a94cce7119d54a5e8c2808119dd099e13382a4a52b0a1c67880ef1fe10e761e8832d0739351614c84e88c670f4c31986191a8949d60048132a4e3170c30f8e10a4df340494b8cf924de33fc93883d319fa0e0c80c527199ee49c467681d51a8a49d430e8ce51f3617941629005252a33aa94bc3811f494a560e1820d044649ba949c0ef19fa4a461e98fe1883e33e27d0cfa100dd3e8e7d18fe0a51f051c09f8ce4a51b1284680528b99fa4a261be8d00895312a428952878032022c05e8cfb1a0201d41c18cfd0702431c67c528580be039c063528385ce05d40b8528183520a1c2bb527f99ce0b9c0b8527d81020a2c2bd5247807a33da863d26b218e036c1e88cff2082491c31941d585020a0c1428cef03aa33b293dc25519dd49e61c08d00a4ef128c6805275a4e233b414280e519fe33dc802807919d60e0c0e1822319fa204c30e8f9b041a49ce1648cf4a4e30a64250821b003a3cea937ccf1063e33ca936c0d700dd49ae1b68cfea4d30b546795263834e498a933cce924cb06a467a5263883e33927f6cce5217e3fb2930c22919d5497e61a837119fd49763a290b799ce06b467a45a18d62168485b520fa41e334c1b78ef8a41f0d9c1b58cde867b0cf4767cecf241e10d421788bca2b310b42198b629bab10640ec4c879cbe321c0a58dd49abf052c0a881531abd3f060698fc098db31540a28c6ca26b44d412c82551a1144d668282571bb923e689a915891eb37d416d48299052497447c811711e94976088811313a520a642f88290232215292dd0c71b85372e92d8dcb075e33f292dc3b1075633ea92cc01f06c53b1e0658ec6a4af20f44238119104d495608a8c32a4a7436c86c827ca4a33ea4637801106a947be41b893b022e242a706ca3513d607c456143c181c60f041f5482187e6208421e4d89880a0da44524d7b81ce01e26bbc2ff23dd1dfe08c86fa8ed30fcc08984088de31da4378875b0efe0e546bb4d219a4235ea6bbc08b010a021c6c48d771c1a05f468e4d77811602140438d891aed493e1558786a49b021404490028c4f0e54313843ca497096412b8d929a970bfc6a548118a322042794c4df1e510e4e1c98d6ea493348c701817b1af9491e30c880ca48b0c2482c4dbf8112021c1588f509aeb05ec6924d1b9b7e313a64acd1b1ae930fe61f8c95187609546204c9584ae096464a51a18112021c8d04fcf8112021c6494cb58112021c7e74c9385fe0be261fcc3f1926096c65a422d845a0b02921c031005e0aea384c3090e1140f6044808b207940d626e90348f5b091418087ad248309f491fc0e101550bce1798512a36b2ebc8da8c30a47b3d74194523591aa0f7c45d47ef8fde29c2913c3751849488e43591ed910e04644164f179e2e42aa8dac36f18511fbe1a38a64811f142c2a08029011200640428d4b0fde023a8d6c0d701aa304a108c1c3044a08427e2c41f07091d462938750974b437c51a4b9992da29f40f689d68f9b46d48d68a1e8ad7148428f84b68a130df425f42cd8a42147c25f41158a821f340a78151022a10b421982cd17320c947ae856b17b10b363e68115085a10cc166856b0a112e5e0f689d28ad714842918b63135e07bc534450981ca01e491a8ba4859b1f340a882cd0a42147c5d7856b037a142427384b68ad71f3408a842d0866148c5348523022224da08ac151029e043c290851f0a46488c913833d136e29c45b781ef022a2e5c2b58ba7174b40145f54b978a7e15047e281a28ad7148c28f8a710a422dbc4db81ef0a8248d45d18b9b05ca0c7c1628ba50ad6061c1358b9723da2e7a2b5cba1050e1484291851f14e22dbc4db81ef173607f412981750a7e150429e81a1172609ec0ad80cf0466025c7bb856b0c020c4291ad011200a2ed45f9838307022fbc88b8beca44748d49114fc5a0222e623e6c7cd0a3e))) (q (q (ReplayFast.packedGroup 6 0x15c14980c724ea33d2198c3d3001a30d494f805719e633d493182c924fa16f46874315800633a2133d28f19d10846824821119da003461a80570542084c67e929f04ce33e40328cf7007a0c5467782890392031c043808b19ce33ec20f83d1065a4454672431580ca3fda133c21319fa201468041f5844a070c01d926d03ea16dc2b34211891e0a4486c90db225a0a94182827d09ba3dfc94c41d5842200ec7d0400d801a34020dcccf119d60a3c133400d86a6003467c8381066239aa006c3b919e207541a98cfd253e49bc67481b919ca33fc1e981a702920db418a800d24a10c560a4836d06290ee6073807906a633f49378ce9070233e486392ad19f506e60dc8cfd06a70e0c34341b9a4de33a4932926f19d206e46378cf0837300145d981b919f233cc1c0813f00ee1074169801f0d5506e667b832b06ce49bc67483d303aa4a7c67f844f00ba49bc6748005027e0b1467a83550c3618642d986050af606e46e8807f02ea49fa18ac1a70f750b2e1e9836720510b1e1638291052b0a543ef42c7976633c420f8dd519ca42fc163855f0b1a0874162820f02710a5689680eb19d203bc67e800399e60b1416a8ce5000633d2136cce5035e3fb2110c4630915084e1eb8169976240ba09bc29909421f7a086c0ef20a6137c152410b89b209fa083cce9186a051c083810b19e233d40328cf907aa33ec05a80b900c633b467980c5017e2ecc1648cdd19d60a94136905307720fb2083c10d03fe041a086c02b011633ec68083d519f2127c1be83628217018c085410799d230d4678810d018e041c6768315186a04340a380b501721c3c6808ceb0942179c785927a821b0a64085cced020f426c67a4005976600bc0028cf9021a339c084810b020e0f5467d84cd074d041e0868ce7020e339495e80f30042009c1098137018e05a467e8ffb201603a46748cf1186a051c87c416982d208846744169800a33e4935816924de30d40838ce5257a016410992c5026e083c2c0416982d233b40108027044233a4937907b186a089c6784221842604dc962810719ca4af407981a7253a3ea2109c21325420a4c678421382d233b40838ce5257a03cc14b8cf519de06bc1648ffc82d305a40868ce7021604249604169a5760a4467892a1020e339467a81af052a33bc0408168826f00bc040808319de33ec26883a6821b04340838ce500fe001467c92bd0042009c14992c5018e4a1407580ef186a33a467e814707a6381a086ccf119ea04dc950810d19da041c67286a3000a33e40838ce50042009c1e980c719fa03a47fd8c35213633a209bd2a1021a33b40838ce5000a33e40178cf5059204dc1ea8cfb09ca0e9a086c15b251a041c0168299021a088209bc10719ca01fc0d580f3257a1542002c005020e339409b927319d904de93b802f06c64a2c0838ce5026e083e0d78cf4826f041c09b8c35217e4a7c67280f3026a04ee7a48565255104de01785be800b006c09d800519fa04dc8a48c34826f083c67892a1005e04ec1b1848f020e4af485f81371e9244dc957420f800a33f4010802703ff03bc9434005805e04ec1b1848f020e4af494f8cff0c6230d41078137217e0de467885951e9207fc7cd856519da01b40028212841f041c09b8f49217e1594163413b820e04ec7a4856506a630d41078ced03fe33c49448cfd217e0b1e95092a883ff00b414881fe841f0d4c61a813b1e9215942ca8f9b06ca4af416382cb19e202d410743538276165c937837f19d233f49338cfe8597041c680837d217e4aa467e42c7844e1f04002820c8277041c672813b034e33a49378c35026f041c67280f3217e04da09dc10719ca03cc09d420f820e339402c92bd01e600bc1078291051e33b467a8cef035e0204359857b253e33f49448363091e342c2c98d0e841f041c67292bd01e600bc01080271766031c94280c901d630d46748147034e04cc7db8f4900fe00042b28ce700da0424085843a83ff12ac10d4169a57a03cc0168551058a0872086c2b50219041e7f082c7053233b414b8cef0392006c060829319e22854680810319ce33d4175810505fa0b2c08380f3005a2ecc4a881ff02d216942ea823f04a640e20ffc01b058e030414c8ced052633c450a829719de16ec0e492bd041e3ce461a805b25420b2c0818ce700fe07fc2b0857906a6491c3e041ff858e0a4c0828103052e0bf46738cf519de0bac00d80c119e20a646768a1512a2072495e8f39186a00bc0168fbd0c1e08fc1208253098207fc1d3847519f633dc197839506d600f41a54a15844e3ce461a45bb858e0a64676805b0206339c67a829719de0bac0e4829319e24a84165807f257a00bc2dd85bd1f7a15ec12083d509820e9c67d45bfa4f20d8a21dc3650d563402165c103216d0b1e67a8107020a2ecc95892c50206339c95f8ced020e04140179001058e33ec94883a6858f4b140818ce7035a4afc6768105020e40042df86051f6603cc0168bb1176628549618cef05d64074289816905960b1c22c843a942b016c5d984c10a26133c50a529180b613042688a15942a33ba800cbb3083e33e496483d519f516fe962810319ce06b495f8ced00b601fc95e80bb252200bc08281070206339c0d6807f257a4afc676805b258a02ec0138021018e16fc0168bb319fa40040748cf1186a089c9638cf907aa) (ReplayFast.packedGroup 6 0x1ade211843110bd1ad6021834923460262359c51d14f119760f886610bda1972355c4a11bf519f684383228cf333441d68cce8c631b5c6fb46178c2e18c44d24653811a44d46ed825b1bcd18de01b80410086326a318d0d70c2e0cfc4cc4617a246435a300d1ef0c02044c08c887a8c0323040888a6c8bcf037c05745d58c2e15841aa80b500d917061d58fb08b7f08ec8fe45bb8ef23e122dbc0fd02d9169606f8597809e02aa2c9c4530ca610f22c0c031052e09222bcc5790b0232141128e488b0308a41118c828af338f464082271c751556026807688f318dc23c455189b20914180827c89ef45cc3fa810321b60b8221dc461096212221dcced71d920bac71a4331886a20ca187c4df04ea09fc2a3830109ee0f2a14ac30f052a2de42938abd09ce145c34887f10e4e13f427c8671098a08cc3fa8aed04762864384893f118e29cc08886fa862f23ec17043159fc60bd2187c52516ed0b1e089880a852b14942718b7684db00bc00f812484cf28941ef8a0a84270eec1d14211a4424892003c0071a9a34f412a8d48841f0ac475f420da0e608346b4815118e108360a5814518b106e6907837519b105a622d8f0c82cf03bc1f7413b9be6321a099c2a92129041e26e848a81e317bc8e540e381c602a205cc51b242101ae63f8e27044a3872006c1291b01002e07e8f6880130c1c1924007800e3b0412c8e82800f096c12b8e76800b038413490d08007001495a800919d2001405c8007017a003461a8cf5050e4a546788cfd0006002a004c005000e03ac678828719e900160dc80070192003461a8005001203c47fd806b02d233b2004c13319e2003461a8227001233b2078c005001a04cc00380f1037233940068106801304cc678800d186a00249304133826600140dc8ce5000e003461a80ef01d633f4674806b028e33b467a82c919fe113c4454133800a02dc0dc8ce5000e03240068c35058a04cc676813b02ce03ac674814719ee3e8c89d4167800a0b140998ced016e06e467280070192003461a8cf1044e42fc2e0413b83723394003800d186a33f47fd80ef19d219f46784133858a02dc0dc8ce5000e03240068c35001233ac0358cfd1ff603bc6748cf1028e360c738406b80d633e40068c3509560b1a035c1b919ca001c00683d319fa3fec0834009839a001c060929a800b06e467280070192003461a805719ea06bc0028cf101de03ac67e8ce9028e01ac67682c9001101ae0028cf1026633d4005c00d186a3e54675803b000e06e467280eb19d2051c0778cfd035e032402b918519de49f42b18678800b04cc0068c35000a08a4113806b19d607346764005826606e46728cf5035e003461a8057000e032400585770abe33dc0068c35007a0012005c13319ea06e4672800701820204000800b19de04ec67581cf19ee01ac002855f1f5e059c3878cec82cf0b24106406b800e03040068c35044e08646764005800e03240068c35000a04dc0358ffb04cd04ee09981b919ca33d40068c35045204ec67682c90e2904ee94b813399ea04cc676813b01024aac677413b858a06e467281af000e0324060800d186a015c2bb857b0abe16b430c8591041e04ec6788cf7026e08a46808ceb02ce435467c848f0595083e0dc8ce5035e001c064800d186a015c0028cfd1ff603bc6748cf10d6a0c5c67392831f8104ee003800d186a03ac18a4133858a06e46728cf5035e001c064800d186a015c1078f3f044e33c40778cfd001300242bb855f2551002600380ef19fa06e467280c9001a30d4004813b0265083e0068c35217e06e60dc8ced04da0844003820f01d633a4064800d186a015c109822519d633d40d4828d0aee02046778295219d09b60039293041d084e0dc8ced04260b141088601000e083c0758ce904da06e467682111f5e084c1628f9919de083c8678ceb20d233d214ac1b919da084c16282110c02001c10780eb19d209b61738cf503520c3a109c005027d08462af8007041e03ac67480ef19fa03240068c3519fe054c954420f9fc2084c107855f0c2a0ee467881b919da0a140068c35044e3ebc0028cfd07a60d54009820d058a04fa107c00d186a33c40dc8ced044e001c0648cff06e2491c03741b9800a49a409f4137807a0dd49364007837204dc67682852542003461a8227000e05a61368cf4800f3f840b481b9026e33b4142800d186a089c950836f07a6001c6778089052e031c0308ce5041e1adc1084007800e33d2108c0570b01001e09b8ced039202041e9800d186a0dbc0dc8285044e4a8402b858107a6003461a836f037204dc6768285044e084410685c31f5e157c3e0800720b508460d7843a8373003461a8cf11a020cc40dc8ced0522128c14a41b9842633f4678833100ca06e41e88cfb05263ee20dcc551037233bc1448081001a30d4679821319fa4a7c678833100ca084402b857b0b7a343c1628293018e3f3c0aa455199e6498c67841b9801a30d42a8822503711546678833100ca08446808293018e127c397433184260cc2266c4df1e9d0ee6006925e866333e41088cfd077233ec1988cef01123fdc7f88ced00c233940068c35041e4acc2aa433199f208440068c3519fa0ee467d8fe50c3a3e6c09b8ced0512343c198855508770b1492e8ce4826f04dc68043b999fa022c7f88ced19f20f4c94f800d186a)) (q (ReplayFast.packedGroup 6 0x86106800d0a7e151c2a18727004a1efc36286d50dce10948b586bb08961b4c1d083230db21c9c21286c522d61aec0d88193004237e43644021884a3c3c34b869f0c72196488186ed08ad00363df800c802f088c5ce400d98ae031405f806300c2008400b800d037e049c37b8df91c5e008c0b882e10e02142c8298319054a09bc36f84d90dfa346c1c9400d98ae02fc0df8021002e049c031806100be0b9437b800d1ad2368c16f8db698af3bfc39387e918ae1b9c21381b10ffa114c32a863904721e0277fcc5703623bfc393842519e53bfe28b87270daa10cc2cd4cf399e614ca62bc3070042315c7b682e520ee3e3a371c1eb0d71008e00b80230dc607ea62bc017004204ac62b830703460024137c06300c209bc2a48d938a160b8262bc307018a02fc15283248e03018c02f8d930e02314c1118c568e0308941148da08dfb1c0437e8cb30ddd1b8e1828017004615fc3714d1b802e00840ba812500060314031805f004645cc1288275063e47a41128d1a9b27018c02f8d8f18a2089c6c94ef59b42315c1128d928faf1f5c6da4c6b98d6088c6344d6782a2052c6b34ef3987e351c0a586529dc33ebc2af87c09daf137482e47778cfe138c3bb40b3816601b2760c45b21fd0b7e031806105920b7c364420d80c2017c01080170f7e04ac106440788b6101a75fc229196139ee28c91009cef0bfc8fa867c930b149429389849ce3134c14b91c69bab37542754e3d9fd60b3a243c467039a121a5ccc3ad0ce51e6684e87988f9b1f345cc43939c7a0e4a6c5ce7102f605e46c54e71800605dc6974e49810e031a71ed24902fa05dc68845e18bc239a271ac1991c6700547c74e1d9dfa3c0c1b38f049a3b01f40418d1c9bfb083c686c2fd1f1d208618082f48daf0e54410434d880a01141a646318dae18c46fe8d0c9c0f013479c80c121aa073425084a7231937f61d88dfc9bef12d461a4df388be189a6f3c0510401376e0a58e52862b01bc637803900050916180824520050bf618a82fc8bbf02242ef454d86de15326eac3ab0985374629190469b070bfc17a4d8183e21ae26b5d24b000535360b981989a933d2c13c46b78d6e283a68bc981130e10944be4d0b9f9608c2683c34722be0c32419c45b1065340608881b30b7508160b090ed040a17aa67fd1130de9169e0d984270b4d33f667f8cfd1ec229a267fc86f10ee108c4394cfd8862109c5254cfb884e108c41844f387be13ca67cc517207533ce679869e99ef109437a457d81ca15f267acdf5006611c43b94cf38cb2114a2dcc0d10b711a8e1e886a299e3316c0a58d6a99df05246254ced86c632fa4e9c1610232274a3b1c1610ec63f22520ca410b6133ae7ed842091eb030c47a4a418b2209e2490ca41124221b22dcc3ad0b7129060888113148116e61e885b899d3058408890c502fd339e71986f499cb33948f88113022229c2672c8c51072046443f4cdd85560fda553c2ab03de2a9a66cc119227d335e28d851d12d12c2666b8b09084e228a66bc423085622ca4e9d0c513a5248666b8921022e20ba66bc11902222252486c28d05163a4a26bc4d7121913de15a84f699a30c049094ccf860e4792666c1a71f81003e0d6800e990f0eac1ce4c8587a64a92640c4ab1a8931fe0428ff298e3032c8dd4c6f806e47fa2d2c18f0b4931660c285b6986b13548254c2d86ce44425d9c30520452ec60338faa8fa306b43e84b77828a3c62547c46523b92a2e0fe8201039e3e7a543c5170a3a29ea540c0df221129be0298f7c831b03f40c6816c94c70a5c268867a837306e4907837106da0da466841b98372298c1bb837319ad298e7798379199906e60dc8ef48fc31f84770474b87061d2a52ac5170d1528e628b85590d2e14bc27e86fb021e104a2e0c517084a17024eec43320fe3e222e0c3f30d5a466432785c1087925ce29290e2921b005445cc4df1a2d21f623a84b68e230a6c004467f8e222a0433f8a8f086621f233fc7111efe28e45d88a55117229bc8218a63150247e433f8c5891731c44540842710f91c4638891f7151d1c4661a890d16ee112c1838711214e15745438a8b12e6146484784df11722772388c87d0a3e30d44868b7708960c1c52a8c2d14de1c445d98c6e8e232a041f0851f08960c1c38886210caa0dec22b814d21251c46540871118df405c5434c59a14e15745438a8b143225ca61acc350caa2a047c4887c986b30b47048a6e985b410c5bbca8114c60f7c8448a8114c60f7c2ac8b770a2e2a3c85383e918592ece1a291d514dd2ec6540843110f92de6788842096ef44cc543463b82c218ea576d0c30a5d29e61f986f5087e043c73d42c78a360b1a50cc45b09251b7e29086de837306e477f4a15895e14e24e9c11902fd254604a8f1504c924fe28c851b162d11b6234846d04a1194e32991351a0d23ee9218332918f108407d87f690cf45fc855483383de45fc2ec480b82221e923c6c51b1015135e26b8d168e5f082474a471583de146c348868b1e8619947b784050f1a1762110c4d504411ade35b87150e5e23e2402c1ef0d651fc617f83208e5f109c39747bb8d061de632d84928e5f216c25a84b310ca20ec4338f7f10ae3b1442a47158d6e27e44aa88f9096a12cc7bf8a111426279c22d85290412217c4e981ef0bb20aa432f86690bee17d416781450581) (ReplayFast.packedGroup 6 0xbb6176870d1201047606d811c8e6f118439b47c781b61f1a494c07f1a39247e28c868a8267149c099491181b24a020eac22503a91eb626c87ac8aa714742a947c787a641020e5c28b039519f68fa867c899307142648ab886c300bc1b087c6866310bc19848f586be0fe4463908c91a7401491e47fd8ffa10942198886915728d42128a3087eb06cc22b42379f060fd411b48a78a4e14945654831a3d2344c6ba8e048ffb222c2168ab28fd32b142128ab68fc7456491d47d1805e1f1e1ff87f68f8b03040df47c3803e02a23dfc2ff0cf91ed6154877e8f030b94376418182b606023bbc4df1ba11dae09480028daf045c36b47658a4e0aa408b842d1a051b7e18486de8437436c10d47278e4e38523afc4e905320b823aec401203d1b3608b86cc85231224246850d0921086e10d829104ed1d5e06083ec8ea714842318cb88e7f331c6dd814d1cbd1cde2328cec8e6305ec3e847279c0e0e22391c1190f191c7600d80ac8e2b255c4b54317856200548b987f522720c5a389c04f04fd172e182827c8b5709dc6f3827a885310b4214886e87670ffc1d9411d8282047229bc1dd049d126689c82e0887f172c89742df85fe3a6c3fa423d8a461daa0bfc10f211902e605c843f02fe0b14291853507f21264320420385721fda0bfc0b9087e08f416f85190e2605fc171853682ff220c54f8a2d0366044429d85ab02fe056c38a8a9104061cd238ac1111da91c4e7bf891085bf0b7c21fc7230a3202e4389853b0bea10fc4588a5702220b0c0f7899c887f1464353864721ba13ec293871d0c761c9c17f8715239a10fa38ac71514591c76526871d114d1c9e38a8a3c8e4708f44968b3514a222ac38ec11119f11c4e11e80b90e2624ba38ac3f914711c4e1fc8a3912011c261ef902e8e03002436acfcf0cf111060de841589ce031a1fec449082a0ff41374399873211041d683ab1a9d110676d83b11aa1017e02f8c4707560ec462243999aa63b8c1d78edc84df3e3c0d0423da3aa02e20e2c30904dd02e60e280b91f9e1b54171823d162e292c4c98a9b03de0aa4742864d1632138c58d423d817207147e786d505c624fc384870109c61c4c11e8cfd088108f6386823d168e109c1cc471394a240cc3d28aa08e1b0bb48bd4441949e240443781b308811c2605c8fcf0e02138c27386cf00291c0632081c5867a47dc0e28b348dfb12fc61946f79e2205b415c81b6815f038405745df9eca1bd2006c00d0bbd1bbe0068e488ddb003473b46e7801a33d236ec00d14dd1b6600688f48dab003446943b3801a0eca369c00d1f7107fe00681fe8d9f003438446c9801a1f8a362c00d22511afe00691a68ba700342e946bb801a480a33ec00d23e519e6006911e8caf003483d45e1801a2d3a2e0c00d1be90f9e00683e68b4f00347fb4593801a434a2b9c00d20e914c60068f6a88df003483640c7801a031a019c00d00650f8e33a866c8733201442142ed8232044c437423d85c611bc54f416589be4542093c34721221e4205cc127127e02e40b28ad3162e22945258b13047a36044fc423d8a3e3ca44938d0116290836183844b214505960b28127017208341cc823d149a27ec45382ab022e07c416085f10cca42ac59189952262138c592423d81723ccc1f9893f024e02e40b2820d07320f8c11e82ec87c70b8c183844b21460f8c23786ad0a7618fc2fa85310472398c42d4531939e07a433f446f949e265c3268b2c87c728b454f924f11050e665908a511156045c1cc892d0b4e2ca21ccc00d13fe1f1c183844b21462ccc11d867d05c62a5c4cc85f103d60e5e2ee920a841b2b644f88a3d11223dec56e811703e2219c2718ada82cb02e428f81271e5208340b2851f1e520fcc176893f04790bb6480892b19f620c408b878c847b0fcc31d420d8a3e3ca448f8a3d0efe0aa47bf8a9082cb293466c892882c7059487a40b985da02e40b181c594ae20144ce4163927e0cf46f440b9927e2c8456c8b3507e61f143e186910d5a156c31f820d1666071427c8b2901723c8481784ed21ee109467b83e307320e5c141823d233201140b1420d89c60832176cb17163a292c659899284df137c053827c847f156c17684ec82cb17843344127824e05945878b0b13223dcc0f78a4883cb003433e4165824e24fc0f2816516261cfc11f416583ca05940f28127163646741f9899b21ce1c5433f41e5824e24fc0f28b1682cb0e54408416382c605947d6423fa33e2c920f2cb3303ca2c82093c4e30c82138c1378127047e0d1c2378e7b164511be1a38e7b166e170459542df9efe2a82137cb1122b62c3211fcb3522b62cc2106cb310a4a071639b8b28824f2c748ad8b18818b207c20a40bf897a121204bcb1d0eba2cd2032c00d08dd018e26c854880c316940c78125025204047c54041808209640e280970ae608fa02fc67918850036367800c80470dac757402186560d22006c00d0e621c3435f87bf00421c7439185310a4e1c4a010c06500c601848a6400d8042003439386c50dce1efc36a86d90dba45ac35d844b0b821b4a010c021001a1c9c17287bf1c5e008c3a987810ebe1d9421983f30b4e1bbc225875700be06c432b85930a4a0e543bb405f88961d5c2a3832505360f7c792402380420b9471787bf0e4e008c3f48025886647da011c427022e3cac3da8ce70ff9))))) (q (q (q (ReplayFast.packedGroup 6 0x482107c1a30332353429f820f2242446c17044bba28a1df21c5c30705623404170841f071612ea108c2910e1214ac0048ccf07da003410884e709c615cc06382750032138479d823d19ea34ac548421185221c241838ccf0012003429584b70e16336c3aa827704ea150c0c7841704211d56270823d04211c2e00c870a8e13145c3aa87090d2243742ad84f90a4a2704271902f166a26a24e0c9c123f2269a5e6c305246e36fc3fa82b122e6090c78886791a0613a413f853d134b4ae424c4709934a32cc4d287550e1219fc22e8b35860a145c34290f7053608cc192827513e71f142b947098a2e138c86e852514fe1c2453049a592a21d5418282910a2e26944f990dd0a4a1a4467c91f7022a156c5e684e70d0a0a6c19285730fca0fe459a4bcd970a47e45a949f3860a48dc6df87f5056245cc33c8243001a3c44681832509d2039413f853d22164ae465249a5921221e44ee8a7c92a314ac4a889a512a625dc86f91f70df605fc68b495192a232cc28b90df146a1c2451749538a561e024a8c29121be47dc561843311191d56148895113e632cc7dd875512a527ce28b8c570f9a27cc384896693e7315c28b81ed0e1227424d2d0df12c125de15482ab12ed2546148851712a22f344f989bf0e1226924f9c2910a2e353c4f986910d72156c3e681eb23f228226a7cd4f13b12f3617f87f522e63a6c29187e302521f945e649518522145c86e8527155a260c48c89ed237e0a744a849f393e6353e14e8684914f229c86e4d2b893e0e1262bcc5721b9327627e86810bda477a4e1c30705ca0c824accbf3180e08945d747bd8e2e1ef216dc13d05b50946027825091e323c44ac8c9c85230a4421d821123aa270a49fc50d127e14b24e1c291138610ec11084e90fb21f14192854720ad270e148843b04210a4629591f7067a0fe41488461162d0a4625e82908d7f1afc376412188920c1c18f91c9034604846fe42df85be45ca4d4c9c307be26a268ec4dd0a423d3a68dc42504c53466073827e9a270f749008a4e9a0f137413f4d038ae60c92554c401155126164c290dc84a32d5c2cb80c104a1126624c8d549a03436c17a4cfba35e0bd262dcda518b608946ca44a5a216129467bc663070e02e20dbc41b036d1f7e4e28853084e26da108c21123ed1c2e04480bd01861f7c79c870a87cf0f9c1e74c51893632fa548c0b918a22a42385c0850e1533d6628838d0171339e8088353078d08468ad82108837106c170477d896e0e343be470b800e329438544bb897630dc05c4ce3a07a336a65dd0111eba09ea656c8cd072a22ea3bec4bd01720d8c3be49ab86f202e24afc8f3135602544af495991e232b41118cba908b0f7c422495392a647e44ac4ce183a6417a66dc4e5018d336631c879099ab44b4004469595f21a5457d4cc7872a40223f4c7e923ed1d060ee91fa855f0abc3a047e98fd243723cdc39507c71bfc1f187428d2b1e6c34a874299830f7c75b448789aa0874355848699573ae47488e75044641347694b4f853a2bb2528c43114a101d605e8074952302e41f4833d152111e622d84788e1b0f743864097969e025a3d6cd1923ce000a2a8c7ad009e154264dc3ed0719228e45988a285130a2c1448eaa873f35ac6c8406580ca0e7c0194c5789f22d1a3f4c5250a4e1fa2628d0dd23ee149421ac435085e48e2623cb3916220e545934c45868e44f41864261812a0982621c45d1fa52a467838b4f1df128865b98a9115d5160686f8a20873f16041cf4c379c3a30dc77d836d1ded30de1b983691e012d5e9208276969f2d3c5b7833f068a2d5a5a7c341068a2d0a587cf07161d2d1e28c9156873f0e7c8274b378c721be259ac27504fe13649514b33866610823dec08b010a0e643de4ad3910a082445b4ab995a62ae2598cf570fee00bc1d34265812a0992418c831186d2cb67a288c68efb1df48104b2986ee30da592c209106d2c6e64a8c3706d634640018b1b02f235ca1d9d127076600ca3c4c7891b860dac6e3474f8e9e318a590cdcb24b6370258dcd8506d6361a234c4690ee52c4e628822318a50de6589837906ee0dcc670437999aa0de477d4b178822150c2454b139dfa3c141ba8ce2961f2c441ef8b2e9617065400448a391460f7c45448318726089441848b387c20f744594add837202e256dcea70296378256cccad06d232aa569cad3195e0ddc7574ad386f20dcc65547d78fae3aec65182271d011f5e74c8ebf1cd9050e0a182270fad050e6d681431bc92ae66588eb106ea3ada3f0ce671a7e0964749436f8fc232c2011c02306dd2a860f68c9a8fc33ac41b58eb486df0dbc65747998f3243d21b7ccab06ce32b2011c02306ea0dbc756402380463aca3bec77d19b51c5e3f087171a56331226dc4db1ba12a5e4d5839513792a4611d8a168e2f1c5c1b38cc094df03b41f647d9852613a22cec3dd0fb105661f081b300d2044c22b859d02b129461f091548f771eec8fc4a4d88b6341a3ecc33f02260dec3ec840e94930eac1d88d58947b32cc68b4a39a1be14ac8fb8a211156201468b4a21a31e2ad2503c48b0a1a104a4ffc4ff081927ee044808504f9273e26d8f9d240d266e439842510ed26660f78d30932f11843b94237896208da4cacb3d07be2d8a4c8c0791a2a1e54510493f82460484364492d87c2281a386c3e11695) (q (ReplayFast.packedGroup 6 0x3a8c56880b721c100de1f28ca91d4e27247528e9f006e2b6c88b8a28806f3a7c19b80bd018200dc72585931d2a0f946548acf13923a946388ec70abe094c12d82570c16399c749867b098213446438ea2866f0ea44e48ea5075a3a8c19b8bfb103500de74f83e519523a9c01b8acf24a615842b689c91d4a0ec43b6875913fd0f9606e80e51a7e392c1f2817502fa05e42db8da287cb037469f89c91d4a3a7c1d886331d423a9c0728e4b089e2b3c064876d0ae215d42d9860907ca02dc81881490f8f107c6f046339d4e3a7c0728e4b01ba34fc4e48ea5076218cc3e34b0181ba32a47508acf019200f4036855f13923a9430a8c8495a32b3c4e48ea501920f941d48f58959f27247528ea7151b0dcc74f49ff93fe368a525c3771d3d28a620f8ea093ff05d40bc85b78b6e38924e4cbf9220d26660a98ea69293146435349278b5a035422781ba8e932f3c2a4443f853a07b421f4163853a07b40b141a1834208cc3a440a3814609fa176c2ed114a249c0888a4a923f23ac4b48111108d237667184e89047112c29084cc8baf146c8b1425d951a14742f785d712922a3412e8acf0fa623722ebca8d0bae208c26e825d159e08f45b88b8b17021ccc46e4823971e247c7b78a8d04ba2b3c4cc89c88bb704443e981b315a111ee16091610be611ec31f89fe8baf28a4546851d04ba2b3c3458f6f2396272212ec25d16022a3428e8ed50bae043c90f90b916e1175e12e8b01151a0aac4a486fb02222372262c1eb2415097627b917302da09741588823124109760db8b910fea08cc51489c9151a0a740f5825d0bb6175c7b7865123be14042624aed9d6e3b441138cde9353247408c8aba92b303340da46038a322bb2203c525080e45da2ded0430eb90e7e4d4839e899700748ec4311802a06de17f81b70622148426a85488623132c17f84e3036e48dc7bf84b703fa03bc1888bf320490c460db84cb246e07f40778f7f09c612dc18882ff20490c4617f87f50562138c68082471a960b1460e8c07051a0c4430185bd20d635644ac9285182d0c4660e82e7058a0c42265c4e3246e3dfc2658521096e36ee0fe8bf31b6f36dc8f044cb8fea132c17f81b70a9136de6d791db2366277a0dbd23709c60bfc29f82b11a0206da6d7c9c723b6289a6d2c5171b1536561838b578a422d5a6c5c53b232643726c3c2a9041238f48e54d8585fe35ac26e8d750fb2030414b832504f635e60c981be9aeb35ac2744d73822206cc8654d6b90c2334264ec29d041248648e54b4f969e32747894d69853a31026afc1ef2416176c7b7862323be14042ec4c4183d639a48098f1e80eb006403a4c3d987631041118c3c99e307e40fb80328ffb33c43fe8abb084e2b226acc285044641aa1a5c367069521f6289848122550d2e2b786110c320cac165834b091e21f26aac9830e6626ea0d1c1a3033e03f48be4d518e8a06621e5c08501160f2a264cb81158208244de447d8a323dcc34881e10ce213221a8c3410e720d4423e4d4f8a3a3ed2693c86904762282511c74314461eaa684c87f1506109c538442d9a1210cc21689ae8e1f1c3c11a4d09908e10944254cf18ffa223a677c41903a531d639b91c298cf03fc85d46a587a20eac3524c4f807a01b491480d31ca10f260a883c90296358a5bbcc751abe313c5bb814f18cd313e6af8cef189d31ce6398ded1bde342488b8dea98e7052472c8d271caa445c72b4b25964a20b25a0cb4119e205440a28c7284eb461489682749a33404468c80789a9b05b417b492d87ba24b234dc69b21c934ae5c58b7b240a37cc5c64d1f9b16383c6c58d1f1af12ece3d68d2106d2325259ac4dd0442408a502cb3509150c8e5028322814b137400e81f9014a08845d942db8b820b6c0194d1789ba07e48a54d0389ba119c0fb848a99eb147c7944ceb856a42f2193c327060e0792659d0e91e25315e0e68f08972f14744b74b578896405a59ac0550d912bb628d851d14d52b467b88182952304644db4a3d942e046447e4a059fea0c824eac1ef172d255e0f78f728e2b1c544ab81ed13a926a60018d6b04b636ba3cbc9a9107607bc42a478982c229ea193c4e90fb21f141934097867a025a3a7c2b5202917863c4874e812f025c6e245d3a2ca42aa296c5d30247048c296441788561e5a1c5c38b0bc2048c20b49c1868a0f8450249ab83ba2d5a4d4c1f115a10086917802093370224042827a88db11b479684ac92a33dcc33f46d98db20d746754921860e1cf436748ab85ca07923fcc2e506511df639386dc848b19e4122475d933610b42198a688eab138c33f47278062427a384c745027e0ae454c46bf83fa03ba2a6cf171f0d12ee2a684bb21be14ac51e91f68a9b410c25844bba1be22ac8fb44b181de078462b425184a2408a206c347081910a61118aec87f710a43fc41db83b647ea1dac02f0eb9083e113820e87170fec7c542a5860a0792108c4b10e4d01860278060841f0f4c2a6412182ea2482077c70923aa08441488709024203bc15182930a561afc18384e3018e00a404282710a86408a077c293054a03bc073820f076a26aa107c52b1a5612fa090c21105261c2418387d90242136410786570ae6022413e420f85460a4c92280c682432544108852b052212dc1498709060e0a9487581bd01de038407381e50716083c25d823d1e36) (ReplayFast.packedGroup 6 0x4066805901560426006890c80b3017475080590f8d02ae74e81a91d4e004c75180830016368c00780010af615dc30885ad023e34fc024810902ea02ac1d481bb089e3a947978ea110123a7a084c1a900263a8c04185770b5a047c69f800f20620424752411f8352002c6d1800f02fa06d202bc0571f2e494a06dc3af1985033606d80cd1d4a34fc084c9391d5103661b28d148027062c69f8bfb01b20ef41df8f4f0016062c69f80d91db23a7c0008da30026389407b83a907763a9408480a902ea003c753902d0b1215949148ca90b16184c4048ea1023b3aa41c083ac8213002c6d18ea7080a01141b9800f009201446548e67245215843078585069e1d8408f40d9831634fc00080d9021202b206cc0d90213007c1d040d99d3e062c69f8001015605d406c8e4b032a04241d140d98016368c75380131c4a03dc007902d0b0e0362084c30917f6018a009c18b1a7e0004009817502da05bc00d802f021202a440c83a6802706947528ea7031634fc74f83730016368c20280450002022c063800f02e6378407a902d0b06162c2e686150c26204c7508f591eae0ea41a48013034e05bc0c38e4b089e04720d3c4c105020b9c12382411d2505ce0818173027e0ac416c41a5831634fc000808b19b6084a06cc5b101b1062e0c58ca9001e3a9c0d28ea106e231c42b286450ac2183c2af86150016368c74f84050656384421c8407069906960008f570116336a0c5c18b034a0dfc1d641a58316002c6d18001002205ec71286ef09ca3d5a0c5cea10316063e753800b1b46003c74f908d1b11062e2b8800b1b4600440ba817b1c4a44e45bc4185880a2292008cea51d3e00441b98ea680233a9474f800f0016368c753876d0ade161c0688405205a00441e9412d9bc2069c0058da302fa003c87985910b62256207ed0f31bc103660d280010da6003c1498e9501b206d206ec37d1d5101ce1bb8ea680430dc4753400b801e03741b283371d3e002c010817501fa0ea41dd8d3f008601cc63880cb20a103f60c283368043002c19b800100420eec2cb4021866e037401080738ae232a2010cd3f004203f471280dd06ca003c638855f0b1a03ec1cc4021866e0374010812d06ca34fc0078c710ac215b40008e6707da0ea4763809b0fc2169c74a400b9d4e3aa4000800b00e632a4751833701ba0d94007837d1d420d5475180dd066e0df475083d51d3e00040058073195200f402b808306ca02141b6818f0316392c71280d324a606942af85770502031a1b6c04f00423cdc005cea3066e03741b2800f1bc23aa41be83831d4232a4020880d1a7e186c7a48279001638921aac0411a7d0cde19b8e9e826b18542c68355002204d219bc3371c963fa400080dd066e392c1b68de11d4a003c65492290abe16342d9433781ba000419b8de106db01cc7e2433786da16dc75280dd066e32a400782571d420e04754436d834e3a94753800f02ea40c42d7856d0eda34fc0c58a411c490cde0d38ea51d4e036c06e8365007a0cda12bcd49190903760108f33067a3a9a010c0dd1952095c7528ea7004237845468403001e3a7c914855f0b1a0db4227860886db003c21b922881bb0374000911c804328a475382571d4a100c1b6860b0b26113c72585630041182e1fc8f8c8c13392c2d9c27918b238922c9cea704ae3a941b680dd001e22a206ed1d504ae3aa406e8ea120860d9475284030002165c010cd3f00423a7a1ccc2791bc1008664280430762008206ed04306ca3a94201800f00020e046548e9f23aa00f49148f590b2e158475183990c1e03722bad22907560cb4739856084af410c0c2c00107d903761968348816f0dc4020c32f07aa1c1c638400f8002037472582571d4a02dc69f857519523a9c0a88da300823a540df8175030a389474e800f0d763a4a020c0dd1c9615d46548adb1d4e05446d180fb016e34fc06582571d4a00040df8175030a3a7471285a714de3a4c82180412176399a2bac2571d4a0eb42b8c3831d510f9609481250202104205bc0dd1c96404405b425784ae40441f24563809e3f7a1f2c25701ba392c05bc0b71b46063c1f2425784ae3a7a05bc0b719510e7687d877c84af000412b836506ea01e465442579a7e0ec41eb8257073a19e4000904887cb00040df439d9d3a021c044808b1f9e389474983c705d61e8a12bc3e519523a5469f8563076215bc31286730136094c12b8e671d26073c531829704963a8c260839c8ac732a430c856318de2c7c05b8da300a615c46428ea115b610746a145719b4603ec56d43e59a7e3aa4000807907023a9c88b8ea081bb00044cc8ca901ba37840a08fe71b450f4e1d886b481bb03746d1814f1d4d0eb6000807881bb2664654800100e502de0a88ea6806f3f548324001806e27247528e9f00020f9465492290abe159430a858d0b663214750841f1d4e378413c8e9d1c4a48ac0d781091b4602dc62c8e4a816f113c3ed817502d9000600080e51c9618cc750841f1d4e05246f040019d3e27247528ca9016e3a841e98ea7222e3a740008d3e816f107c56d4001959e272475280c901ba038406f8ca91d2a392c0d48ea7066e000405b4337889e054c7e19252806f00dc74f40b782a6015c0d48911124d00de75383e5195200dc69f80df1c96054c4e48ea5089e2b3c5808c4f0aca15a42d986090d4a))) (q (q (ReplayFast.packedGroup 6 0x16fc14b885509ba066a0ddd1a90562106a097c1ab10fe12bc25a85551efe449441e887b10d6082443783e9157103f607e812f10fd03f607e88550482084a07ec241097619fc0dd80fd10d90906271887b107a14948c18429080d04be28c883d025e21ec79982e310d628643358690825f04bc2ae886e825f11d409788771006410c439412f825e21c2109c67f1ee6078488785190ab21a044a4865108ba40bc87b88111baa13b41eb8233071e21c414d83c51ffd06ee33f845d0a3211d415890f70d1608cc311882100e643d20b5c2b10cfe005454c88b910ea056c0b58870825f21e441e81bb1efe04bc43541e388b61eea0e2c635143106ee43c83a910fe03bc0f0918310f6138c33f8799072a21d2097c12f068221bc2ae887b08b61eec43b412f825e21ec2ae84e310de310c33f412f943204bc7c041b589d640bc34184f50ef106ae438887707be145c81741a7a0860fea0d2c8710b7a474c4b9887a8343149484041959296250c1ca8934831f32b446f418b856212620c3cf9306c506164d48a3a82fb1dec35c87ae82e73e4c7ec90c8826b22ec8d58838825b46fc4b0894f03e2260a039c79700e5047e6db8e86823b33943b5411b82260444518410990de21dc084871910f10426401887281fb058c41e40f1884e049a074c1e101b7112c18480a70342071206cc88d0222045c48c90b9156902ce06c80b2819b0b8c15240b3935e2acc53482a901b62d940598ec316c502ce53480b3141e137455989af01b6375c0668305117a429c58a806901d2340c10e80f101ef155468c40e9935e2acc45e80b3141e03a45b380db16ca208c49b8111144503a606690a7135e2acc06d8dd7090e22f458a806901d203c407ac555044103c659d8b1507d20f7465740e9819a26bc55980db1bae121c45e8b1500d2118c0598a0f041a450c49b812900ee044462940db819a036c38c8b6281b726bc4028a6881b3033417187dd01660a9450740cd96d203645b485170166283c0668b6701b62ba418090ad0466037686e84f921ed036e0668b6716d2145c0598a0f14d2437434886b909f219c40f090f7098608cc1828b5d0d0a0e5414d8fff167503365b484e30199033e35e8290819b456c5b240b3819a033c0db80b315d1036686f8ab2819f2d9c0678b690a2e14ec2fa90dd09f213f453482bd21ee095434240cf9efe033655989af14d202de28e80f0816729a435c81eb135d02ae6ed8c8281330ddc73e407390ca21e40f5884c80b31acc4a8404998f2384c1138e16808b1f644e1403f809200fc00082c500160d94664804500e6355c02c8ec88093002c01f801300921d3c29080510d9246247c981fb0b82074c16e841d071101ce022800b199200fc11a801308ea0d941358d571dbe1e2c3e48ee4808b00fc11a8c350016011202cd02b18dd012606180bd007e08d446e40458fb2332a01fc03f00260d7c108403f98ae004e9038291218214d400989cb08760974246854320ae26dc54b86ff0ce24292009c43b2182002c0098d451949004e86087d8801714d4005829100260224042803f09ba172a01fc085011243ac003874c8027002c246854320ae481c70c84770a6a0a442a2848908ce143c00990c1008a3ce47f3801b00920c7c01f82f504de339402c403f803600fc12740598362143c17a839f00af277c50b88fd13ea274c50e4049a0920c92022c46708ca0a4406080e901ce039412583a508ee068c0948ce500832c841cf8a0a807f00546a64021860a341a009c00b091a15140f24011818213a2005ce07046a013479c80c1186a13a2000ce9f1d4e00841b2800b1b46004465480390002004c751800f080a15d406e8ea4804300446548e9f00e63a7c0058da3001e3a9c846818480230474000cea1002200042b8818e80033a8465480210016368c01c8011000205d40098ea31d420cbc02e80571c96020c0078bfb008220342ea8d3f0c3e16140c385691c4a01c464b80f701aa153c08d8e9503c60c7473380510e75004600880451d41004600080571c9605d40088d3f1d4a00fc02c80d7009101660098ea31d42203430f85690002015c7258175002234fc01f800b1b46003c64b80499f2232a2022c365031d000602b8e4b00263a8c750832f0016368c00780011e7a32a401c8ea7016e0dc469f880d0baa186c3078e9f0c8a202420283a9087245a4077403f9bc20114024858f0b2a181c2b6859f00020034749803f1d3a0164712816d02de006c01782ff0cf9016614581ab062500fe0ba803f00b2389201fc17500ae392c0058da3010e061c32b8d3f1d2a00fc067809880b300040068e930016368c07a90451d3901266f0800b1b46003c9158e9c808b002c6d18de100263a8c75083d5001e0ea474f83af1a7e0124654830b008a40fc30d861f1e9215a405990ee8093002c6d180f500263a8c1ea80571c96003c0248f67150205d47128ea703560da481681350b05015e0098ea30016368c753805707aa3a8402c80ab195200e4929855f0b1a107c07e40ab80263a8c02b83d51d420f44752837f1d3e107c0058da31d4e10140098ea3001e378407a8d1501b634fa02ccea700020d945258ca91d524a9c73540579d3e3a9c02b8a4b19520da475080d91a7e107c09640579d3a06a475380131d46020c0058da300020164654803901a6042402b40599d3a) (ReplayFast.packedGroup 6 0x1ddc41f8399108d0eb607e838b109a07c41d38853075a210428f8253073e0b7c41f8d31077b17d41ddc5190a750eb607e838b1b0221321d3c38b109a0e7c1d3885101fa3dec67c883b24ae0c143bb43a789c6456c427439f81fa0e2c426839f041a214c1d38fbb10750e9e36083a589ca1b3a1cfc0fd07160e7c03980150d7221021cfc38b109a214422e847c87331ed407e438b87160e64423884b214e090428d86ca87330e2c853904311462abc07e438b87164234087885319f203f21c5c853085a0a440f088531bfe03f21bfc51910962114817436d80e61ae21b3ccff0f5509d6892827486ab11241c5434f8dee05ba1a6c31919f50cde1e683e6865f144420d431d87fe2cca0acc43102b10c5e215859c862b06dc18b4211842210ea189c11123710c2e230918881d30aac66b86fb0d4e1ae4087891f0bf603a2181c30316ae02e2120c2411efe08fa120c9791086259415482410df6422c08790b913250bce6bd8ccf00f10906473823f12ca3dfc4bc880b108508fe4ce823f03c20a4405c423f92ca36944ce423b80763b846ac40dda25605b2052c45f0e49008e011823f14fd008e0528023210629f2011c0230ede08ec54180cd04762a0c853823b1506037433f8023091e121c4b68a35041203f4052863d060a0904106921b14e6241c0598cfd0ed1090607e896d149e01a406e867f08c6008c52e83e91a2632bc81a80768477029434e9176814b029411d423f81ba1d5211dca8301ba0c4c33f40a581ba19fc011823b041a241c539866b0ede033451a823f14fa1c646b58df7014a25b453f8487001e05bc5278529041205847168e27048238a479a8c7b06d6125a120c66b06ce125a11fc76f0046033451a80dd0cfe0c1411d921b016619ac3328241068a08fc52742419f02138c53f423b94ba090453e90a70476293a120ca5d0cd608ec5278f7f146a08fe11f855d14fe124c4b6423f88b6102a11dc55b0e710376011876f01ba08ec1208a7d00460c14295831d09be16f4299823f0d39090606e8241142a2a0c28b80230d520cba120c02301ba1dbc185823b819a2a0a06ec0dd174a2a0a06ec2410166146c06e8a7d146a29cc4b683f30a6a12bc11d8a7f0cda117c29482af0cea1a3400791fd054e0bbe1198d828483008c06e8a7d09ba0c141208dd114b909065398395048108ee06e8a7d146a12bc11d42418046037453e84dd146a41bc53f83e312d908ee179896c81bb12ec541845d01ba293c11d8a5d1a260d0439586670c5a29748788a728477147c0118a730482293c0598cfd05dd037625d8a83146a130401183050aba25b453f874307c619b43308675215647f40f0823301ba29747ff82a109d103761ca8a72804725b40118a4f01ba2a0c799831514fe037454189d705c628d421f90a714f9008e11d8023066e08843e6402386ca0c547c9836318ae0d340b38f310e2e0d941a68f3102ce0c547c9836314fe037454182e3146a0824011434d86ca275c14e831514fe0374541834d05c628d407e8555041201a4653434d862a275c14e8a7f01ba2a0c7bf872f14690cde4eb829d01ba2a0c1a78e83069a0cdc355434f86ca0c5411d80dd15060d541a7853886ab0d9418a8a7f047628d489682091cde0d3e11084b8869b275c14e831514fe03745418e65041228d419bc2e31cf10c56271823b862a0bfc11d80dd1506275c4b6829d0cfe13b434086611c12485c0598a7d214e136c2578a4f14ba0fa41ee8c2f14190c5611d80dd1506275c4b6867f001e058c38c8a7c847725b453f80dd150619fc4eb8f7f146a1d0c32d86831e25037618580dd14fa12ec29580dd14fa275c4b6831505ba19fc0b1800e81bb138c4eb867f0476005406e423b974a275c29082df0cfe0376007851704760372197c4dd0a661c141988a4e863b12c4541431595060c4e271830ba2b629fa17ac3f90a590bce3a18a7e85bb138c18b42819e220bca137c30109ba340c10d818b0f01091e14e81eb1a16477a116d0a71655003e116800f15f908b6521851d048e08b40878ed901de07846c54263a32a4372123c0b31486110c44c422d99f2290a007c22d1efe290c44c898d0e32003c57c4241888e1332116caf70427290c402898c801f2a54104848f04262bf41728695090e003a109ca9504122ac48538ad700d2084c0598117045a07841108a2315f5084e84690a70f2a263456b80691efe0fe47c58ae3152a26348538ad70a461c6457c83e904120f744618cae8377032c85a8314835721a44ef8117142d069e88c902f07be2a0a0d2c8051379068618280628337236c0b5c1ef10a5042628e80fc8207207c1f240fd820603f443c9043021104be08180fd10f20ea428b81a5034e37a2084c103075204240d290a710fd042667e8103025e474c08492091bd221fa097d20902063654415812f02d621b443a816102de1b1c41e8cb310aa0a9441e887b05c621ac6fd82091c5505ae2908d8510aa32cc41e412f90f6068443f4103820603f443c4103835621fc29a81ab10fe148443884af107a21ec097819b040e082443582b103760b8422c84630f96040c0b5816c833712d4257886f07ba21ec41e85211efe361443588550a520a7427886830d12171c32d8659045e125c1b8826310ed04be0d5887f10e204bc43684af10ee47e43408675044221ec33f84e90fb2)) (q (ReplayFast.packedGroup 6 0x12e48ea830716ae280c1ee83e905e6337a0b4c0690a6a12e4183842b022e2d5c1f4892d02f505367bf848f0a6a475406689f913c608240a685eb0be60b3c31f84ff13fa109c8cd414d819a045c7bf84b91f9227c418189f707d200544fe83df090e109c75b40d981e214d425a80d91efe47540a6851f049a05a450889ed04120f342f585f30c7e0f5c27f82ce87af466c2138a1e879b3dfc25a91d5029a27b47a08a1085df336411c42cf855214a42fb86350aa60b3c24a83f102623e320b4c45b03de1764762866913ce17d408b8fc702d2278426b89e4849b215c7628864829b3dfc0f58c9d029a477c78f82c30a020a9c126888d01ea0bbc6af424d9efe045c5a38ab4829b32742f885f30cca18fc897888d193a2ad455f8239158503662478f7f029a404413a825301e214d485391d507060e043a5824d100a404406c8ab5117e26541048dab1d6e05140a78de30bca394206cc3cd041222345568ac301b2109c1ef8dcc879b0abc08b88b5119e0f7c75784051d6d0abe6d580031b5230b46d3424da2fa0404463414d8a6a475425a80f1029a3b1467a8f7f1e660c1c1ea8209055214a428e824d167a2d141f983a516aa117c282424d9efe3ccc18383d5049a123c1e682af1bf60e945ba84e90cf2109c1ef875715d90f568fa8154855f093410482af079b0e940598b6d08be1eea157c48f1efe0fcc6f983a51bf613a45c38757084e3302126c6e1117e22d446486cf07e613946f988d883c71a64598414d9efe201455a888d022e33d45618aad084e2afc59b8790824f1d147d3813f0e3a0662078c48f079214d407e83071efe147c01183d523aa03c42138a3114d610fc35b8f29079a2962078cf7f091e0c1c1e483d523aa03c429a848f1efe147c794820d09ae07f4126867f00221f5c8088ce71a8e0e3c1f189cc8023004482440f1891e3dfc18383c907aa180c0788a2f14b2297c52d83f308b610fc4e882090a521d6c28282af054e248451f40f19efe008c183848f07920f540788a75024e299a078cf7f00461e4431c8307091e0f241ea80f11462078c53540f180460f7c07e8f7f01e21be451b8775021e08240a68eb71ca61d5c23743d58046429c5ab91d507d233f49008eb7041228bc5198a31154628b21e9c27f009a2a2a1e6c2090a520f7c3dd91f90a021a0c34485f90cb20b3c0a4845487933dfc6fd43c5a25642ea1dfcd971b3a0dcc6cd436f86de2b641bb83711d59099614e8264876f22ec5328b4919d22b921d6c519172d0eae7e4800e8287050c3948cbc8287359c0a143a786a603b45bb42e386a20f24171814518d50d4677a8b130452089c6c74335809231f41118c7a861318c40a5805e85c70f24394414d836236b40a0814d1bca32c43a2833485830fe446340d798e6396c6f881411b6902ae0558dd281a30b0406b80d118710b0664680cb1a5d02966948d2f075634b2031caab05822b0c0318a9f014a0d42160c535214e2a7c555888b07d226041ee806923aa0fe448b81110512318c1368e6b118d0a263ca908c82f7337c3ca8dcc82d30b042818c4482433f1c00740a583de2602031c1210046222c25d8ac9130215740f78ac500c6245c088886680c7148c2248063158e43d432f86690ca217d47e3800f11722aac0528abc8243008c23a888b13d6383425d8ac913021574562912f0cd217d4161810f022242e448b41099f16240a081c2c5010e02240428e391d9a356c77881030e62373a081ceeb020638040448ecd05aa0a240438e7f010a356c01382c502123d348ea90ba82133ae47488cab0ba242c2081c0851ab6022476680871c72009c16286b101f2163c7de859f0206373c7788e7f208a0a2c858817520363a42081c2c5010e38e40428d5b011205ec73f85a081eb003c13180f5113e040c06690a711360c241bf410382121b2a07ac2630a6a098c07a8893074e226c25a80cd09aa118c0b48221112e040c44a84230241040e22381031db104860f08169105e225407e81210bbd03d613183a7113612d407a8263074e226c25a83a907d203341bf84af113a3ccc17188810d56082455c43a784c60e9c1bf84b3113a14641df8ebc874f14641db430992ae03f20b4c169019a0c24449889715460eb2184c3a7113e0834131416982d221641e2889d074e227c13190a711360dfc897829d0cc21a04279820d112505a61e2889d074e227c131851f09b23ca482e8893112e22541ef8aa3019a429c44d834702d1018e1848062878b03f41318719113620141bf43a78212098c44b83a7214e0ede36580cc874f226c1d38893076e0eb68ea8894874f098c67a88591ef603f2131c8a101fa098c44d83ad08d5098e45080fd074e0a440f08262874f2954450430b9ede459a066c0fd01720c2c45880cd03c23692066c0cd044222ba185c30b1efe220a185c0fd019a22bc05c8719115a0dfc64e885b1ad6224435e80cd115e088405c40cd8616220c1bf80cd10b63c4c34085ed239603f2185cf7f074d03361d386d1019a220c05c83a70a3e0f14448830b1b090f1605c84dd01fa0dfc1d391a50d7219b40f08743230e22b2185c4af06150efe0f780fc875b07bc1bf43a7916203f41cfc0b91b4a0e660f08290871710c421580b28227247c089811711c504ee09d8b1f06ff0e2c426837f0d820e7c41383a710a60eb441d8305019a) (ReplayFast.packedGroup 6 0x12e47bf8f3302e6035c0a18187063e0c6428f801109ba0a8413e8199005a0ba40828aa90e8a118c96140119efe3ccc0b980d70286061c18f851f03322aa4231801083331fdc09f8f1116ee20c459241879efe3ccc18f81730a6a147c25c84811552061a0a1cf7f02e6035c29a851f06a2050c0df8f7f02e619040cc8d6d030f1fdc09f8f11030d066629a84811efe1f4428f83050ff62aa46784197890612e20c3cb77019a0664592416990fa1fda0a1c17306a2050c09f8401020a21f20a1c00308423c440a180cd02d22c920a1c143074e089c62e8c5f18ca445c63141698bc203b458d40d79af6345403c80770aaa1a1c072801b0fee04fc78880d7019a2ecc59240d781ae088c0a4cd7d1b3a05246b0414d80b206040a68168830309b41b14169883e05a20bdd00f027d05a602c908d01b2016c7998f7f02d22ddc18f8b4106a2050c143822718ca312c16481af02f601448c5826b04a631b40e5838b19fa2a7c54d8787153905ee8508c6118ba000c021818704a616e480c8c6282d3016485080d91e663dfc07e8b2502d20c7c1a881e1058617cc2d4817b2032065a0bdc1b122f105a607e8f7f00b20364592851f02d20d8c0178333054e0afc2f985a903be02340c0817b0ee1077e7bf8b25019a05b40ccc7ad165234820cbcb21078e2b4a0bdc0e119260d8c13487c282d323ec1b141639196082444440d980b23dfc06c816306de03340b98c531b5a05a40a98fef1afd05ce160812882d3369c6298dad1b5636a40a991171afe27cc00141639af634543ca85550d0e368400182af04b6363a06cc0d9029b496403b40d981b203341b1802f04da314c6d6814b027e358a06cc36304da369c62983771b5902b66d58dad06e6369a051c1ef068e11ea02cc0a301b201647bf8f33060e0f542208535095e02b41068cf51e6607f47bf830707aa0d842ae844b1322147c004814d027e058c00e91d5025644340028c7f0f7e077c6a18b7706da03d20b1c51f0a6a112c0a68355235e3db468684d705750536016801b0802359459683b31e8a06743a28cbe815b05342ae853500120a6c0b4855d1efe0bcc0b1814d09c647540b9817b03c602b20bdc3070a6a12bc271814d00124164847867909c105ce1838535095e05340049059024f19e40fe40ad87d2049c06688b30159049e5bb8ddf032e049a0b4c4af02d1058e7bf874502c6147c07b813e82d314740f780b90e1a425a0b1c14d0a6a12bc2ae8f7f0a3e1434287849b165a06641f4901115b905367998f7f060e0f54220412787160c245848b0481ef041489340f185c61f5a056cca11d120ddc7464059814603c429a91d500b2036407b80f11efe475402c83e901b20c1c093814d16322cfc55b83df00d210c41548cdf048e02b4509414d884e045c0a68b0d00d20f840bd414d884e0f7c3c8817b0c7201a437c8b22824f22b446088b71546232a07bc4b9169a08b41f488d101660f740348117071605ea078c0d9214e20145c290a723aa036402c880516d62d4c46b842705de2df202cc0d900b214d46ca84b880b308347bf90a723aa016456588d721162daa02cc1ef00b10366183851f01b203c48538a8501ee083426b867f148a058c79489da81ef036418380f123aa29b48538a8501fa298407b8427004503de8cb86550d02008c1ef845709e606c438840f181fa14d452984b900d24754536842b16ae29841ee833f06f6188431c910314ed036629a84af0aba03f418380d9017201a4078844b1322049c07b8cdf07c2008a093c0fd021b10c401140f79e660c1c225899101fa02e4034851f1e52423c0fe89d90786328c14e8c49197a0964086828f196d03c629a84af0aba02e407e91d514be29ac1ee842b067e334c1a98ef881b314d4257855d01fa0c1c28f80b9004601a421883e110060364078844b1e5226440fe8ca323aa2752078d1d514b103662ae83a906820fa477c40ad9322150c07b40a381b203c42478f7f0a6a12e48ea80a3029a05cc6ca80ad228a0d8c46340ad8a3e3dfc2478535097202b409387370842144c1b18f932486088400a41279efe1d140cc800901c2049a056cf330a3e3dfc24788c30a6a12e48ea831f037a0bcc0b48303027e1c2400d8d6d015a08841a887d70a6e054461f4303837a3dfc28f87370842144c1b18ce3002a490a0b9c0f101b2028c0a68f7f091e3ccc29a84b923aa0c1c286840116ae05cc18183a5063e00547c782f3079a0f5c10e912523ad0f5e0b4829d02850f36247851f18ce04ac723801d043a093c7798168874b123c0b985350972100428691d50a3e0e946338e47091638cc90a43a59efe123c66a830302e614d425c830716ae10048ea8e3520222ddc0b44303880209367bf813e82e7123c29a84b9060e2d5c2868f7f23aa121c26a824d074a0c0c0b98220874b06f46714303891e12e4245804d00a205a46a88b76849b135428f8c670915028e799830701460c7c82c83a501460a8424784e88147123c29a84b91efe340c183851f0ff6028c126846310c2144c92182bb06c6041417440a389ba0ffc2008cf1014600ca126c48f0a6a12e436f8d030a3e36148fd8b0b1f3d05a606683e902d20824443888511122a8c4454169957203320a6c48f0a6a12e48ea8307029a05a442f886316ae21741f483da82d30534247853523aa01a40b486b70a6a)))) (q (q (ReplayFast.packedGroup 6 0x1a48e8804f1f160e841f4805f16961c342188cde80931e944464043804214d425784b301723dfc094804300d2319421587a51569010e0108535095e12cc7bf88bf111a1eac2f9863f00860fcc46440438172102421188ce805f3dfc29a8021005e12bc259851f025202e420f813f225603dc2f0849d02ce0d42017cf7f1f4e4232010c535095e043c84687e480232ddc18f80f0800b01640029043211a415c2a380110b4a00ba008cf7f1e66004429a800500b242341609057031a151c2a1904304da0e84265821d06fa0e04853869308060d942958021063e3e9c3eb827f037e03240218309009201444e881ed14bd01460f781eb14110126024805118d2327c6508c910d463262028c14b1bb2089c6ee4043887201cc3218645009216342b2827918d231c4682402f809e48fc19240218022001482185351efe016484682c104da0e84265821d06fa0e04853869308060d94017802100be01540218e451c820ec405240438086054c02880fd106e20b4762883480ab3a345248e8a804301640088365214e00147bf9043211a0b0429a838106fa132c10e826d074200bc34983f90806008402180510212244c4988ec51265010e69a8c3b1a7634dc69c803d0085014631b817918f23884711806b1c3e010e0a98574804324a471d80d11c8a380c7208e431a460f44021832d073638fc1a486b502ba0084306402f87f2100c295805100aa02ac01781b30146016a055c02303de2d2a02dc9291912320c63b8c8d1872322c021805b03860e6c196815f1ec5028e11280a3083e02aa051c1531a81015607e81ef1169014602f82250076014402a81531d2e494a02ace4d1a4a0ebc72740519d62292475b402f821207bc498402180b646f2002c0210022429c29a80591efe147c094805101461d14002901107060e0408c91810006015405780d8800b3dfc051874500a2001402c812900420044853851f230204640fe835118b604fc016801b005e03cc20081051ebe144c083847301c613040e4811b0b4646c4418411b989a08946b741199e663dfc028800502aa0c1433c8324820f35c46cf810705d603d2083cc531b5a054c6bf40a380a2001402c81290042028c5bb80f502522ddc07e82ab0df603f2071cc55044a3642051c05100b204a401080110a6a429c7bf901107060e0400180d7014607f405788e11b2e36746cc8d9b1ade358488b82568147000c129830504ea0abc07180a3041223fc419891880a301640028011004201447f78f3d0709014628f8f7f1e6614d48538129063e0c6c1c0835d020e04640fe811b04020aec028841919c2144c26790028237147c67741199bf60d42083c02d225608741a8400580b204a401080050021028e033893b128e246c48581ef1c160aa42e280a3046224cc14d84df07a60592071cc950f5a30b468f40d983fa238441b8d9d1b32365c88b8d9a815f07f464a83931a421eb468f911700e502a664a8d210f5a445c68f40059efe3ccc05782ff214e14d428f80a91f9e07f41a782f9000a1cd206bc74516f1015600181fd00aa363c6ce8d9b0726365c6cc91171649015647091bf0412478a002c5110a1e0ae415b87f707020d741a886c5000a0152057cf0b03ae360a010c01100b2043c84680210c0102a61828cd1013342cc2744021a14e1f947bf8099038a2522008c0591efe147c008810f079200842aa908d0c020bb404c820906de0d8c47d8f931b0a1c9a04cd2230236245408b88fe804314d404c8021054212e411084e88043008404c830513e60c9204cc02120220f240878f7f01321f5c8468601105202a407880fd193a47b2054c0af0af218040548828815f462c00d813e81531d14098814f01fa07ac0248177105a14a46c340999e664044046810f1efe0a6c18f80e1015e02a476c801b0c0204fc0878ed910522ddc63a807308f21f92010c10f1e663dfc010829b063e35ec04c80d7211a2ddc300882901fa038c119810701ea3c7c2f885c91ea6327406c8b24820f3ccc18c920c81af00846bd810f1efe04fc017908d06c60bb40b381b881333ccc01083190a6a3dfc25c809901ae041c7bf802d027d041e799853509720c6459a40d78e8a0bdc2878106813314d425c8737020d008629a8099004212e204cc3c9021e3dfc04c823301ae423407180f100f201dc7d280c1003a1dc412440e3905203f40f583970be2472c8f640d98232221a06bcf7f027e147c7bf83c90132035c17f8745020a0bda06bc10f01b204fc016801b005e1004846824f00ee20a417687d706c6144c478846306e20da455087e481330f247bf80990e8a324c071813f021e006c03b87d7211a20a41768c3f01ae054407e40e38e8a03d409f801b00ee1f5c0a88335187e23dc61e40d9820a04fa04cc10f211a20a46a3865305da051407e80d703d603d406c851108420d8c00f8077187e0a7404c40d98a3e0bfc17d831d19da3c4428940d783d6351c155829d0132091a008cf7f1bf614d402c8f7f0a3e03640a6817301ae00440a1819701c61fdc210810502d1038e0288f7f1e6605cc200816306360c1407185e1027e2ddc06641639efe423c09f8f7f02e60f042f080cd13e62dda0a1c0111efe3ccc0b980d706a20c6418f81430fee0fc4288824d16ee3c4407e8b2505ee03d43b1816282870384042801b01520a8406340118a6a) (q (ReplayFast.packedGroup 6 0x88421d84e9052e01ac00980c10fb2148403385430a8e122c1928339037e06446ca8189032633ac3ab80411409019e0348221087613a414c832f064e0a5c3fa806b00261f64853852120ae36f405583071b2a00242a482910746019c0d8847f1e4632e428980a50b823e3c15382d30aae1bec7bc859b021e48d417187de815736f411084e9052e1fd405580791bd102ae6de8ce5014a02a629d86fb0bea0aac161898f03d627d2034c0690902118c230850f0ebe107c0058388814733947da406980d200740fc804d00a642348538dbd03c2148402f8f09065e144c15380a3014a016415e40a593be32cc4ba40a3854e01e429986970d3e17b432c82bd01fa008c22981b10e7e0b4c5bb407991f210b45a7875c80d314840348b591f26137403c870521aa0b5c16886d880f301a41ae833b006208d43e481fb00d71484182867909ba09ec19280df1af101a62908cb90b8200cc28981cd0835019e6958b5080bf0d7c108405180a22d8202dc33d06be016c273873500be1b3c06b4063867a0d7c1588063229a401c1748217042a4adc17e824b12423c42031c2b109ce1cd402f86cf2271017e19e835f062a005406b8d7680b71444101405580aa0cf468488cd09ce138c46f87df00b60b9402f826305ba357436791391e22401a02fc8c500aa08146b48f1d0d9e23e202dc8c5119a0fcc28d86ed04c601540f283070c763c7202cc5f51b7a14ea02ac6eb0fda109c40b4051919a109c5bd404389761f8a020c06700060c441839011200a3fa467383fd01de36f40208559035617146a38d090fbe07ac0f340218f9a01cc0d988e080231ae407a4005825240447f481a2800700141bf8f7f0a6a000c008802100a23b640898043096a090402a88eb12fa1eac2f9865901660e2c1f083f480ab14d402184b504820dfc0108f7f00a23b64089842b00aa10ac02d836700b1016e4bf89b90f560f842f9865907e90156472836711d9010e7bf804311ca0aa401080511db20dfc08986fa80870dfc0108f7f00a23b6408980550086016c4be87ab0bd63b647bf897d055226c44d9845b0e3e1c6c1d48535135a154c167820b09720d9435781f30ba5016e010837f1efe014476c81130f4a01664bf83f31302109c163404380aa0dfc7bf855d0482010c1a2908b1305010e1bf80211efe014476c804280ab0dfc01080511db2044c6e280550aba0e2c12040559efe0084028837f1db2044c2eb8ed9136625f44d887ab1d8217c2028d043025100860108f7f155e0dfc1ef88e9101625ea024c18102e500860248535096a0904257802101660fa4144908d030206e2024c02106fe3dfc05988ef00c626fc08883bd0f55010e08987a512f9008629a837f1efe045c477898113461f4c2f885f30cca18fc01089bf096a090419f841680430c3427f840c8023000c002801106fe00848ea80b280433dfc84589808023000c29a800506fe3dfc28f8021096a4754008820d09ae25dc1fb89b1136a26247bd80e912a900468ea837f0022109c4cf802f87be2aba008c535096a3dfc8ea855d06fe00bc1ef899f0022269a017cb07005d004608b8011149a3552008c01112f500be8ea851d23d6267a010c0030a3a0014365824080231ccc4d04003800a004429a800312ce008c017896b0f22010c1208aa30041010e25a91d512de465c4b4402f86fe109c0104011800a000c6ca8003041a0042010d1d512d100464b7867f0a3e07a4794894c80073dfc4b0837f11c6000c008855d004204a44b48113004606cc2138c651b1a1f1410f8bb102ae38242cc4021802214d425a855d12e2238c1bf90430046259c0d983df211a410c4b3896f08b60eb4471810f0d2625ac66385bb0cfe258c2a8916f12990046471853506fe3dfc120801102e6060425783ad14a2008a008c241000614d41bf8f7f211a25a4089842b18ca37141a2837506d625bc6e68dc9095e0fbc0bd83a6800714d47bf80111e6614d41a9901111c63dfc4b0837f0aba12d41c08971075a25bc06b81730a52116c8468113000602a418d85e508420fc428882f712d61e844b1401186a6404403388e306fe09046bd80790f2a01dc2aa82891f4a030400e801b12d2044c10c813f08560c5c0018149015a36d46e281c3068a16d2002cf7f0a3e01640028535096612bc0178021002235ec68a879500ee0a243438fa5003a006c09f8c51004633f402187710d85010e78880b91a422704482401180863dfc29a84af09660044895849f01fa02e402481b88023008c02180210a3203f429a84b30022126c24e908d19fa1f5c0b381b923822402008c023008603f47bf8535095e12cc28f8011017201a42188aa907c2337c024c13f1fde2dda008cf33008603f429a84a3083e0042021cf7f0a6a12bc259812905821a4c25180b9004603f403484310fae059c1f08cde804303f47bf8535095e12cc05c890900d2010c010812905821a4c251810d1e6603f43eb831f191e06cc01140219efe14d425984af008603f405c8069021a00846324043817203f46bd80790f2a01dc2aa82890d0e030400e87e514d60efc10c842b015a088c6da402f800a14d425784b300b23dfc40280b9004200bc6bd80790f2a01dc2aa8687018200741df8219015a088c6da8db106e636ca017c0210a6a12bc25980b91efe0d8428f802f18a2010c1fc908d0092) (ReplayFast.packedGroup 6 0x26f404080e30dc62bd2071c31105bd02064de8a1d053a020412e84e3170631043c08af481af038c50e89bd16fe0a7432e85c51ea6035c56084c90c9a138c5c140d79abe08cc3fa8af5055635a476180d71705038e071871508d5038e4dd8b4f143503660018a7b150e04bc01184331bd1029e34f86591a35028e5af90ba811b24744798c9d11f9020656089bd193a2872033ca9112e9015e0ba81b100ce179c02b809502390156854816e8023235402a88bb01b2004407e851d031e1a44315907d0036475409a4055a086004607e805519ca147400888db0a7617d40b582c2802302041d4805519ca20e400888c511aa03f4372847500f6175c6a7877f065a011c28181c7055a1c8c211854a80ab023406c88df002a349c07a80fd060e231428e86ad0d2218bc31f864f0ce2056c8fe825d0102112c4668055036206747b68a7901f60404803833c80ab03f406c88df011a005469388d50a3a1a4433891fd04ba1ab432c805508a5023604080a7089600441c790668103004406c818e802302041198011118a036446f80fd0a3a02348138838811b03f406c88df04660dfc05188db10460232051d079213a44c2046c0d911be08cc46a88bb098e45048fc408181fa02040cd88d5002202040f08305118a137413e808d0146208c45d907d0c564292051c8c501fa20e4672877f0e4244fc153815b1ea2098a040c0fd0d72098c3fa8780802321a407e808101fa004406c80fd0a3a005405140df85361dc206cc0df11b603f406c80f5055614743458f6f22ba088206cc0df11b603f40db888f1ad6036206fc4e301fa038c44782a901bd038e07e84e3036e097407a82ab1d86214a06fc25d1d860dfa06cc86909c6097464e885281af138c12e409d848a027466d40838d7a470a040c1eb10a501fe532890f012a277a03ec7c508dd01ee03e80d70a5e01f403f8083010213ec292851500f61d9c27180e30cfd01ee03e85250a2a149c27d807f0106020403d878f088a138c325879c80f7036403e85250a2a035c29980df01d201f4295807b05ba00fc03140e981be01f427d807f010602043d387b101c7192c22240df80fa1494271851481b301fc04086770bfa17fc3278f7703c203641dd84fb00fe020c22287f281b30a4403e40d78d2e1f3c03ec0030dd2035c00187ff0f06036403e87ea81b3045c213908480fb035c00187ff04be1e0c03e8523047a009c38185db1ae61e7c16f87b681af000c40a40d181a23eec0488533086604ba068cfbb004503063e28770817b0eac0114027804e0c1429184d91e9e017c001803f1155017e00c805e815f009c26c823d19a1009e001801b803600fc06083050eee03bc0f080af0032009c05e8125037e1bc435c91f5012502be01f80ae818300fc00d83051dae1ddc05584bb22a614cc34e855b01721c34275401b80361124055803f0a46347426683e9161e12fc025c2e51dd1006e05583050eee0fa401f83f9060a1ddc05580d10746030400e801b05763e3c291804b05ca2c3c7188ee31b72065406b818e8097144c00f801d060a014c027804b166a129423940d1807e1e02060c03f05ca0c143bb80ab07f2148c376874102de0e8c0608ff5037e037c7cf841081832c3c1f48329247e38c477180d10182354a06bc1110f12291a068c3e9161e3972057c2e5054902ae057908d0156475434940af800602bc8ea908d01563d6c82b803f07f20c1429182e521ca234c34d80ed206e0e32057d08d015647547ad803f11ea0fe482185231eba000c1518c9b206e12da055c0ab23aa410c01f88f5211a0c1400182a30b2e02bc25b8fe7193502be681826f166902ae18290570a864754821908d007e23d413b827f1e163d9c2d28fa700060b9409d405f805240f4056403f80be00fc029908c807f0fe4291803f04e6017e02f908c80eb04f4170405f87f2124403a803f0156017c1fc85230ee602bc06881d908e612a421040d1815601d417040af815601d4291831c80eb475402f830507f2148c03a8f8b015e094203ad1d5027a0c1403a8125009e09fc7fa907680eb0b540c5403f802600fc26e8003229500fe0558773007e11941fc90fd00be0c14068807501ae0e4467840d789ee05bc67540d189ba148c224893f20a6266a03ac01301561dcc7a68736807f02ac3b9846709ba017c1828075208642348ea803f09021bb4128407581561dcc23284670006034422380751a2e0b6a03ac0bd00ea2a3c1f587bc81a302ac3b9846708ca13740018d17220a0b6a057c01d135502ae28782b5015e40d405540afa3aa02ba060c179032902be15a82b30562017c18283f90a46410c8468411073a150c12840ad8a8608044fd406ba3aa3d5202fc06b00be0ad4055d08d07f2350a035d043000601aa052c1ff070901ae02f908d00a61364287881f01de0a9c08786fb034e2992033c3b71269017e84680670ee611c423184d9060a0fe4291839d13f60bd433c805e80cf1dcc231847108d21364182813d05c241c410d405f89b2493413686dd0e260492020c13d05d20ad4016914705c1004e009903d018601048e984e88083429c00991a1017a022c0448087058a0fb403380410f0a205c40087b90faa0aac84c839507be1bec3158ecb1c6e41f43988eee8083017c0204067a07a19fc3d980cf1049010614881e121ba14940be401380d2))) (q (q (ReplayFast.packedGroup 6 0x2b7c52b851d002a2ce40db8051154900560218adf165e130400a882309ba2c3c02b864901bd015e2608b27188e08f421e83f31639010e5978a570482010c05c8823005e2c42021c6e3140101066b4823e806702dc11f403186021cf46ba402b80161dc2014d0770017001c005800d804e0152005c003001200447e782ff000e06c402a800b025233942268d1d012e0d940128099001a018c02d400d801a008c4a280b3240a1c8a006cdbd08a6195431c86f5238224f2005c0071f9e195c02a800301e5001e271800b0006001c006802b00120c8460c80290342017c32b402b80120c14014c1fd023d0036001800b096d001e001800b096e29bc0058007008240141c6400789ca000c2b9800b06360c7c004810b0e1636dc66d8d3d1d1e03940de895f04ce329486d80068017000c005846309aa02fa005cce3037a002c1828323214e004c172400b9bee004c67181bd00120974075848705ca1fc4000900d01b2023482b80568013002c004903d001a024401483050a56336c15180e50ff1002e0048291001a00c404880090052347429081f703f2381c8fd802b046a002c1c082f109022aa415d8b59006500ae68a8f311f3d0036048800900523474295800d05ca4032006c02905460a8400480310122031c46e800d010e00ac042808b0126055411b83b902ce39ac1e387bc806302444a940298062002414881e1012200a43f484e70e1d00c600482910a420fe48308412805314ac8fb8da51039002600486bf2086017451c402180fa067a004c05d097600840048077036206f4021800d004e33cc40380290cae1bca014c02316ea2d2c4678b870dae02ca004c021006200a433c80088063017429582e5004206f426c830706420a8401889fb018d010e013804280530c1c043802900320214056819e80bb0084183807b00ba01e40148019015a09c203cc05d004201e40de800d0a56195c20a86f3096e03bc1f680411e8e0e3203cc05d00ef0084183905900ee1b3a02ec07b019a1a7c32c86970bda008418386bf0622017403c800900ee112c18390490a62027c03ecfd11f1d01e629581b100f2114a03dc02701a10086048802080bb1f340908022804312ec01091f700ba03442c0405d897602ac2c040418afa1c9c1b18cf6806343ec32b402180424064020402180ba0084182807709d2008401880ef00f643ec33c407b80420c14192403180421364018830500ee01ec06390af014213441e3407b860a00a400c80ad079501de14983248063008418281670649008602e80210976229a010d1c500f600c402080770a8e01f401090571d9d00860fe8e6100423a4203bc07d064901068e28041003e02e403b8378808302e48e2805d06c630da018c6bf0526059c03d805d238a02e4020803106c602ea020c16700f601748e280b900ca010400f8363052602ee942866280cb1bb40db82b106990106149807b00ba13a4020806480f7471405c80bb085e040a02ec0b900ba12ec071405da38a02e4271805d01ba05bc0648c8105c2076c198807a8193471406e80b900ba138c27380c881bb0b7406e8bcc819302e4198816f08da01ee1628ef11c0238e473f8ecd01f2003c07a828b13ba3f7202ec0cd0d3e196427182c509ce44e420f917308da0cc47788e391cfe3b340818f03035a4074007828b082a0174302845101920f6403d40e3a3ee10bc39640d9947608244ba409181220332067c6fb0a061e32066c0cd019e00fc29180e3001e14cc29785250a2e13ec14a843507f218ec06c80a7208603ba06cc3f9002634cc49540cd819e00fc299842f0866033400980d1a0861afa067c5331d9e004c3ae87e3100a10b205dc74701a2201a053c52303a63dd420940599b7a094c34885dd00b2029c02ac2ff1aee0054859816d23220152053ca7104a6288426289b680b3016453880a715d63c7c4db40a794e206dc55d80b7136d020647e890f124a252c62088f280f701ec05d40518d160c2c110404583d60992012c08100a203640018305008a029c06780e903c200940f789b901de1ddc42486cd135900965ba8025119103a67e385f50d4214bc14a8533086611ac46440cf95de084c4c5826303de10cc2a687e715e2138c57940a7808a0364067800f014e45b40138ae6814f248c76b882315ce2b8421280a70a65033e06780d8808b0364001839f008a32d404e8305216613a40748305216632d43b8846f0ae6009c07b80fb0203004c11b40fb996a03ec06ec0dd22e503ee25d805b157e250409988c881ef0c3c07740e9996a0c1485980d78546031a022ccb5008a139c3674045996a03a404e804480a3020400180d715ea014440080f70cae1c0207bc80101e703a44e140df8caa1a0406f845481e315647bc868101bf06c406f84ee81d30ac4490405196f62a1c4a185590caa009c00880511f11035e00180d901d22e0c543868b0c4614ec2fa82ab0d721bec0f080f101ae2dfc89889bc81af137406b40f185561bec08790b916c2045c00840e981d206945bf409d813a3342074c2211ad61af457a40d7821e250c8768a0716c1020606c800301022c9c05c80d7019e2b5206bc0b90a42000c5938a8701c63f3454e408181ae2a1c040801301e203dc8e980e901e607ac4c240f781de0784079c5ef1f8e1d4454940f180261e02074c9e907321d42040c521143a) (ReplayFast.packedGroup 6 0x147c29182271806301c25f8043078a2f140a88c048087123c5ff92290abe1854165835f180100ee01b80190a4200f400080210a3e304c6048bf7181a305c25f8c0f091e006428f835f18220b2c30e8f9b05ca0b14687403780420064290803b03fa073c13582530afe014c01b8c1317422ee46078bc707620dd47638151182900de01b803b039e15fc01a852103fa094c1358001007a008428f8043044e300c5db8bff180e41941d8834b093e3002021c021007609ac0e7857f006a14840fe82530002147c02d4037807609ac01081cf0afe014c01a852103fa094c000803d0a3e00dc021805b97562e4c5d3906507622ebc1a5849f1751010e29e853f079e148428f852300862efc6108bcb0c2e0d940dd80578012019a021c48f008630945ff820f093e307a021c48f026e157c2b086150ada0b2c8328bc1093e2eea01bc01918262e845dc8c0f006e04da01dc0190066305c00c803317ce00f45d0803b0042304c00b8001091e127c1ad8c10806700f400b8001091e0084019804317562e749198047975e01162e1849f0c3e2ea41658ba68087000428f803d002e00cc2478021003214848d680431806301c25f849f06ca3004831855f0c2a0b2c5ff40438002147c01e8017006600ec24780210a4248cc7d7855f0f820d9425f8c31026e3092019c48f007a00845cd8be517de083c5f6849f17e5005e01980171736089c5f240178452005a019c01917422f9c1128bf6800300f401080190a42147c25b8baf182e30c460391ad050a089c019836500861f24615804517e608ec83182c50ace17a414f82530001011629081fd04d6094c5e08c6f1faa2e62021c51f0a4212dc6188019182e089c8d68c0b0086072402281e1001209744e390ab0cd217d428f89750032305c7e385ce808b010c00c8c170a42150428f853d17e609dc0fa8db704760b1425d403d803214842a0851f0a7a081c01e84b721b62ebc60b8043008a2fcc13b82291b6e2574203895a808b006429085410a7a073402e40438a42094c0fe8019182e2fcc12a8c0a807b12ac01084a1236a0e1c00a4021808e123c01e804300b60d9402b8b9b17da2fc40108beb008a00645f380d50a3e1f040368be502962fa417282d517a1015e023801900ae2e845d78061044612845ce406180ae016c5d78ba7008e010c5d4801917420d9424784a1173a49c4919405780b60d940218047091e006401d8057182230a411480d500de157c7d792330942300202bc03b008e010c02d807306ca123c00c838900ae303c11480d500de157c7d7923309422ffa02bc019065601dc02b822500c1015e01d8365091e006402b855f0c2a3ebc031806189422fda02bc365003201bc929807100ae2f740a88061178d01de195803b06ca123c11480d500de157c30a835880e70d94247801918662eb460a8c27007608a406a8c2300de0cac2af86151f5e1284602806383860d5a02dc0430a42147c37e801500b62ea41b48ba680b700541bb8371183d010e02380430a42147c2844043975e30cc1af80430029015e00c80d501962ee2023c03d003200842b58c25175e305c5f980d50452011c076901907da0d941d4806f0ac215b4307809b17823f5c615832d069214fc2a0853d186610140308748808f00642a08324804300845d38047173500f602b8365003214fc29085410a4614f402d837d245a2ebc60b803d01aa018c3a49071180e089c14287c10ace17a47fc80a280c7015c02d837d24a9016e02b805b071101762d581fc80b7147c29084b721f600642a0832501da105202bc2cd002a2ebc0218c32808b157c30a8e1080870ddc6124021807a00ec5f5401980ba0064010850b00ae0b6418f805b027a0b14021848f0a7e148428f85230a7a018c14984bf06ca01cc022811500ee2f645e181531c8e004419b80ee80ef0454291803b00ee2f6c5e28bfd02a604a40d481750f2501de0e1822503aa02d40698fbf17bd01165f08c0518362fc4069828d008901ce29090fb024d018e02e80430a42147c90e405d80ae016c021850700b9006602b805b0086141c00c805d883e12b200cc05b083e148428f8293097e01740738f3900324a1202ec53f0a82148c5d68115172a04a413880a480b7015c6c9802080af010c2508021040e0b1414d85210a3e148c60c831f05aa30745f18bd30352015c00880fd06fe04e406685910d3a16c42e4822b045e07bc8708ccd22da22fa02bc53f0a8214f40a38141175e41343a44021811e19e4290851f03fa00246db8be9063e14840fe851f1b6e2f64021829b0a7e150482484e301c201545da802102de02040bc8bd480a300246db40438a42147c25b800900a2010c33c40518a42147c6dd40458386089482a90628087141c29e80890116030c26984e8808336dc5e1403398622ebc91380148003147c29081fd0a460b945d18be9000236dc0968073044a12ec4d8876512dd0056001800901720104231803315be295c041803315be010c5008015125e295c58882411e3e404c022404194ae00cc56f80431402010459c40338086280452b90990bba01440198aa480a3010c5008a570fea08cc26282408087295c00a892f0a3a14ec2fa804315be43b40138b1c8087005452b851d0a7617d405c852100862a94158917300623c444d2404394ae005449787a9015e2c7200ac0b90086)) (q (ReplayFast.packedGroup 6 0x112c0054007801a00440038117019e422c3fe8019002500360088007022e44fc08b800f084e033a003c011016601640368007011200bc02c806d060a44fc8db80610626056c8b887a500e1001e0028823008600140158061227e1ae44a4810f03c2005c2fd80db00d90016000801d001a00140038084800b00141ef80011b7a40ba006c083000201cc0028dbd101e47aa003ccdd00210016003800d01020054048845f000202cc00283f30c4d0056000801f003a0b9c011801b010202cc0088117017a17cc080863f0029006e00e8023000e00340218aa700dd001e00f803d0036001c1828cdb05460c9200fc02300d2026435c801d803a004c00f401d803a007e03c8067001e0f7c5eb863d0022007c0008060803f08e4002401d805200661588f7f005645cc3fa8019008205b4253807480331fd412181b709d1004e01583150032004c00440198012000404b808f016e00c2004c05b000236f405040018002000c00483f91f16022a000d043000200241f4401783e2028a000c0010006005c00484be8003000c000804a802f000c00082e50006004400480171db2022c1f48db9003233140a88ee6803300247d280090006004400b8ed901160fa46dc8e5d029e3b9a00bd057001200041fc8449002e2c5c2308048802f005c029806a802f150c00480030e6e122c2428027002e12f400083f9132e0094022401780121cdc22485470a86122c337802d02da0742004c00906be084400480ab0006014402184e31ee60032004c0030122423408780ab2086000400480138a3a17bc16187ab00ba07ac01b4009806a01340da80768003000c000854320ad00061fc803f00320024000848b08c242348ea80090032049400983b480130fe409180190026006400f803f07f200740048463002e13541d08038803b007401f8056801300648468053139e00fc087804f07d2022c04d8093001100660018055005a00741fc9057007e111c22480b10032008402187f502e200cc0234055807e0fe40539057007e112402a816f00af1fd40db80650182092a02ad057088e00fc22480551e4e4232023c449007e011a02ad057007e11240218057008f0154023807a80af00fc019c0510065011e0f880468067415c223803f08920014019805b008f05fc6a740338086011c8b98079001e00440d9811100663dc48ba404782c2344435c807e806b027c011402b8dda0b9418880350daa00aa019cf85030600cc0314015802a011c2074033812a019a018c05700f9002e005807900aa137c3538647060a3744002807302c2433200ac42b0029005e26a801680370c1402f400b80460294039880f000a029403983f3001602243c6400b8066027400580430046006c041800d000a0f7c04690f1229e18a2005c0310122021c00584e701ae1dc2018c083009a0274006803100ee1e6c0024031891e0ac401840a580360276043809c814702848218dbc814332cc026409f87be020a04dc51d00fe2ef204cc1eb00dd011600c82ba8013002402240438012010a02cc00900b101fe004807e812f00240c2401180120042049c00901510246004825c811f002451e408d80121fba045c009161d02260048ce4810f00243c2408580122d0a041c00914c902060048b5080fb0024479407b801223f203cc009148d01de0048a3a80e70024538407180122aea037c009138901b60048a1680d30024512406780122b92031c00913e901860048aea80bb00244f7405b8012277a02ac009121d01360048974806f00244c3402f801224f2006c009006e2c0c02a80090022013401b8b03001a1bb45b98b8d005e252c41289cb05ca05645e68069002900360048037001a2c0a01bc0090022002433f802f171a252c6b9800480530b94014402f80122e3401b8b5b005e19fa01bc009006e2c0c33f8d95006628ac02181f11f8e3dbc36d867e806f002401b8b5b171a0f7c33f851d01e101360048043001219fc40289ca808f0cfc00a404593be386c4878a6506860982021c047008a010c023cb89000a2a2488c86ad0c7e009c3478b6e808b2bfc5448daf0d71010e5448a27062a2b3405b89c6800300048e7404180020a0201ec001034100ee00084cc8073000473840378002135a01ac001117100ce0008f28804b000407f40218002077200cc00103a5001600180090009005e81e875308c60fe422380c50dcd00160128a870d962dea000c0010a7a1504002852103fa01342bf81cf1975001600281150012000400c85210a82147c29e8bf11b6e404413f4005800214fc2a08523000a14f400c8541002e09fc00485210a3e010200bd011000300f401080190a42147c000848f006e005c0198ba118122fdc8d68eed1f5e157c01a8365097e305a01ac0190a42148c831806f17ce00d401c912b02562f1a019c017006e0004247803d0042006429085410a7a00cc0fe82530b56070401d91ad0086300c14285e32461010e00c91ad0a7a150429081fd0b56070400e82532256123c29f852300860114037803902562f143a4820f093e2f22022c55f0ace3ebc2f49231053e0a0c5fa40438a42147c1b284bf244d00ee01b853d00321504290803303fa16ac0e080170002123c01e802117562e740239230802f00dc000803d0042005c01d804317562e745d18b9f175e123c28f82e5058a011468740438a42) (ReplayFast.packedGroup 0 0x3000200140038008800b001c002803b1b7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25998 : (runProg 6 (evenMask 217) (s25998,get4 s25998 0) p25998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h96 h98 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s25998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4644 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5256,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6422,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3606,(R (R Z7288 u52 52) u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4799 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5399 u90 90) u112 112),Z1129,Z1129⟩,⟨Z2590,Z6779,Z2590,Z2590⟩,⟨Z3827,(R Z7518 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z422 65),(R Z4940 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),Z5579,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2946 57),(R Z6899 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4114,(R Z7825 u52 52),Z4114,Z4114⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5095 u84 84) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1854,(R Z5830 u109 109),Z1854,Z1854⟩,⟨Z3390,(R Z7072 u28 28),Z3390,Z3390⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4695,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R Z5293 u112 112),Z969,Z969⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6610 u98 98),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3653,Z7315,Z3653,Z3653⟩⟩,⟨⟨Z289,(R Z4824 u76 76),Z289,Z289⟩,⟨(R u96 Z1210 96),Z5448,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u119 Z2646 119),Z6801,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z3864,(R Z7590 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z473,Z4969,Z473,Z473⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5681 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6928 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4152 u84 84)⟩,⟨⟨Z703,(R (R Z5140 u84 84) u109 109),Z703,Z703⟩,⟨(R (R Z1919 u103 103) u109 109),Z5986,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z3445,Z7096,Z3445,Z3445⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4754 u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R Z5330 u90 90),Z1049,Z1049⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6720,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3715,(R Z7403 u98 98),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z321 71),(R Z4863 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1312 u28 28),(R Z5486 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2719,(R (R Z6840 u28 28) u98 98),Z2719,Z2719⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7641 u52 52),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨Z547,(R Z5030 u109 109),Z547,Z547⟩,⟨Z1724,Z5713,Z1724,Z1724⟩,⟨(R u126 Z3206 126),(R Z6967 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4216⟩,⟨⟨Z811,(R (R Z5173 u84 84) u112 112),Z811,Z811⟩,⟨Z1965,(R Z6094 u52 52),Z1965,Z1965⟩,⟨Z3505,(R Z7146 u98 98),Z3505,Z3505⟩,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4776 u76 76) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5368 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2535 121),Z6742,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R (R Z7484 u52 52) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z363 71),(R Z4904 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5534 u109 109),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2821 u120 120),(R Z6876 u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R Z4028 u76 76),(R Z7749 u28 28),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z609,(R (R Z5073 u84 84) u90 90),Z609,Z609⟩,⟨(R u107 Z1805 107),(R Z5766 u109 109),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z3352,Z7039,Z3352,Z3352⟩,(R Z4275 u90 90)⟩,⟨⟨Z864,Z5208,Z864,Z864⟩,⟨(R u56 Z2047 56),(R Z6334 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3534,(R Z7217 u28 28),Z3534,Z3534⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4654 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5262,Z926,Z926⟩,⟨(R Z2159 u46 46),Z6450,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3613,(R Z7299 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4805 u76 76) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5406 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2610 u98 98),(R Z6785 u98 98),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3831,(R Z7541 u98 98),Z3831,Z3831⟩⟩,⟨⟨(R u65 Z430 65),(R Z4946 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),(R Z5656 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2952 121),Z6906,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4123 u84 84)⟩,⟨⟨Z682,(R Z5105 u84 84),Z682,Z682⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5841 u112 112),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z3417,Z7076,Z3417,Z3417⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4734 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,Z5305,Z982,Z982⟩,⟨Z2256,(R Z6646 u52 52),Z2256,Z2256⟩,⟨Z3674,Z7327,Z3674,Z3674⟩⟩,⟨⟨Z294,(R (R Z4842 u76 76) u112 112),Z294,Z294⟩,⟨(R u57 Z1239 57),(R Z5456 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩,⟨Z3874,(R (R Z7595 u28 28) u52 52),Z3874,Z3874⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4994 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5687 u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 Z3033 57),(R Z6938 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5144 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨Z3456,Z7100,Z3456,Z3456⟩,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R Z5352 u90 90),Z1070,Z1070⟩,⟨(R u126 Z2393 126),(R Z6727 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3735,Z7412,Z3735,Z3735⟩⟩,⟨⟨Z334,(R (R Z4877 u76 76) u109 109),Z334,Z334⟩,⟨Z1358,(R Z5492 u112 112),Z1358,Z1358⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6846 u28 28) u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3990 u76 76),(R (R Z7650 u28 28) u52 52),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z553,Z5049,Z553,Z553⟩,⟨Z1734,(R Z5730 u109 109),Z1734,Z1734⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6980 u52 52),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,Z4235⟩,⟨⟨(R u1 Z823 1),(R Z5185 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u98 98),Z6142,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z3512,(R Z7154 u108 108),Z3512,Z3512⟩,Z4494⟩⟩,⟨⟨⟨Z161,(R Z4782 u76 76),Z161,Z161⟩,⟨Z1105,(R (R Z5375 u90 90) u112 112),Z1105,Z1105⟩,⟨(R u121 Z2544 121),Z6750,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3783,(R Z7492 u95 95),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z367 71),(R Z4910 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1458,(R Z5544 u112 112),Z1458,Z1458⟩,⟨(R (R u119 (R Z2874 u103 103) 119) u120 120),Z6886,(R (R u119 (R Z2874 u103 103) 119) u120 120),(R (R u119 (R Z2874 u103 103) 119) u120 120)⟩,⟨(R Z4043 u76 76),(R (R Z7761 u28 28) u52 52),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨Z625,(R (R Z5078 u84 84) u90 90),Z625,Z625⟩,⟨Z1820,(R Z5772 u112 112),Z1820,Z1820⟩,⟨Z3359,(R Z7043 u28 28),Z3359,Z3359⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨Z873,(R Z5214 u109 109),Z873,Z873⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6362 u28 28),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3550,(R Z7228 u28 28),Z3550,Z3550⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4660 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z5271,Z941,Z941⟩,⟨(R (R Z2183 u98 98) u108 108),Z6506,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3635,(R Z7303 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z263,(R Z4814 u76 76),Z263,Z263⟩,⟨(R u71 Z1161 71),Z5419,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2634 u52 52) u55 55),Z6793,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,⟨Z3839,(R (R Z7562 u52 52) u108 108),Z3839,Z3839⟩⟩,⟨⟨Z452,Z4954,Z452,Z452⟩,⟨(R (R Z1575 u32 32) u63 63),Z5661,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u121 Z2963 121),Z6918,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z691,(R Z5127 u84 84),Z691,Z691⟩,⟨Z1873,Z5864,Z1873,Z1873⟩,⟨Z3425,Z7083,Z3425,Z3425⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4739 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5317 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2260,(R Z6682 u52 52),Z2260,Z2260⟩,⟨Z3689,(R Z7357 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z298,(R Z4847 u76 76),Z298,Z298⟩,⟨(R u121 Z1274 121),(R Z5465 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2695,(R Z6814 u108 108),Z2695,Z2695⟩,⟨Z3878,(R (R Z7608 u98 98) u108 108),Z3878,Z3878⟩⟩,⟨⟨Z493,Z5006,Z493,Z493⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6942 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4182 u84 84)⟩,⟨⟨Z758,(R Z5151 u84 84),Z758,Z758⟩,⟨Z1937,Z6029,Z1937,Z1937⟩,⟨Z3471,(R Z7120 u98 98),Z3471,Z3471⟩,Z4407⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4764 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,(R Z5357 u90 90),Z1075,Z1075⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6734,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3756,Z7418,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4884 u76 76) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,Z5504,Z1369,Z1369⟩,⟨(R u119 Z2761 119),(R Z6858 u98 98),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨(R Z4004 u76 76),(R Z7723 u108 108),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨Z561,(R Z5059 u84 84),Z561,Z561⟩,⟨Z1765,(R Z5736 u112 112),Z1765,Z1765⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩,(R Z4256 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5197 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6178,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3521,Z7174,Z3521,Z3521⟩,Z4539⟩⟩,⟨⟨⟨Z165,(R (R Z4788 u76 76) u90 90),Z165,Z165⟩,⟨Z1119,(R Z5380 u90 90),Z1119,Z1119⟩,⟨(R u121 Z2551 121),(R Z6754 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3789,(R Z7502 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z386,(R Z4915 u84 84),Z386,Z386⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5561 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),Z6890,(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64)⟩,⟨(R Z4060 u90 90),(R (R (R Z7792 u52 52) u95 95) u108 108),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5083 u84 84) u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨Z3376,Z7055,Z3376,Z3376⟩,(R Z4290 u90 90)⟩,⟨⟨Z882,Z5223,Z882,Z882⟩,⟨Z2083,(R Z6386 u108 108),Z2083,Z2083⟩,⟨Z3568,(R Z7244 u108 108),Z3568,Z3568⟩,(R (R Z4624 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R Z5285 u109 109) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u111 (R u107 Z2226 107) 111),(R (R Z6562 u28 28) u52 52),(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3645,(R Z7310 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z269,(R (R Z4819 u76 76) u112 112),Z269,Z269⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5443,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u119 Z2640 119),(R Z6797 u95 95),(R u119 Z2640 119),(R u119 Z2640 119)⟩,⟨Z3860,(R Z7584 u108 108),Z3860,Z3860⟩⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨(R u96 Z1643 96),Z5667,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6924 u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4147 u84 84)⟩,⟨⟨Z699,(R Z5132 u84 84),Z699,Z699⟩,⟨Z1888,Z5970,Z1888,Z1888⟩,⟨Z3433,Z7088,Z3433,Z3433⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4749 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,(R Z5323 u90 90),Z1030,Z1030⟩,⟨(R Z2266 u43 43),Z6716,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3708,(R (R Z7393 u52 52) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z316 7),(R Z4855 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z5469,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6829 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3966,(R (R Z7628 u52 52) u108 108),Z3966,Z3966⟩⟩,⟨⟨(R Z518 u43 43),Z5015,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1704 65),Z5703,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6954,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,Z4196⟩,⟨⟨(R Z782 u32 32),(R (R (R Z5165 u84 84) u109 109) u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1952,Z6058,Z1952,Z1952⟩,⟨Z3498,(R Z7132 u28 28),Z3498,Z3498⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4770 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5363 u90 90),Z1082,Z1082⟩,⟨Z2507,(R Z6738 u28 28),Z2507,Z2507⟩,⟨Z3762,Z7439,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z342 7),(R Z4890 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5526,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u126 Z2807 126),(R Z6865 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z4018 u76 76) u109 109),(R (R Z7741 u28 28) u98 98),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z5066 u84 84) u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1789 u43 43),Z5745,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z3331,(R Z7023 u108 108),Z3331,Z3331⟩,(R Z4271 u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5202 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2035,Z6294,Z2035,Z2035⟩,⟨Z3528,Z7202,Z3528,Z3528⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4793 u76 76) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1125,(R (R Z5393 u90 90) u109 109),Z1125,Z1125⟩,⟨(R (R Z2582 u52 52) u54 54),Z6765,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3806,(R Z7512 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z398 1),Z4927,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5567 u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4084,(R (R Z7808 u98 98) u108 108),Z4084,Z4084⟩⟩,⟨⟨Z654,(R Z5090 u84 84),Z654,Z654⟩,⟨Z1836,(R (R Z5819 u109 109) u112 112),Z1836,Z1836⟩,⟨Z3384,Z7063,Z3384,Z3384⟩,(R Z4295 u90 90)⟩,⟨⟨Z909,Z5248,Z909,Z909⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6409 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3575,(R Z7267 u98 98),Z3575,Z3575⟩,(R Z4632 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4650 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),Z5258,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨Z3609,Z7293,Z3609,Z3609⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4801 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5401 u90 90) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2599,Z6780,Z2599,Z2599⟩,⟨Z3828,(R Z7520 u52 52),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z424 65),(R Z4941 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),Z5582,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4115,(R (R Z7828 u52 52) u108 108),Z4115,Z4115⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5096 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1863,(R Z5833 u109 109),Z1863,Z1863⟩,⟨Z3412,(R Z7073 u95 95),Z3412,Z3412⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4704,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z5294 u112 112),Z971,Z971⟩,⟨Z2253,(R (R Z6614 u98 98) u108 108),Z2253,Z2253⟩,⟨Z3661,(R Z7316 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z290,(R Z4838 u76 76),Z290,Z290⟩,⟨(R u96 Z1222 96),Z5450,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2649,(R Z6802 u108 108),Z2649,Z2649⟩,⟨Z3866,(R Z7591 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z484,(R Z4971 u109 109),Z484,Z484⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5682 u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6932,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨Z704,(R (R Z5141 u84 84) u112 112),Z704,Z704⟩,⟨(R (R Z1921 u103 103) u109 109),(R Z5990 u28 28),(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z3446,(R Z7097 u28 28),Z3446,Z3446⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4756 u76 76) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5333 u90 90) u112 112),Z1051,Z1051⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6723 u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3725,Z7405,Z3725,Z3725⟩⟩,⟨⟨(R u71 Z325 71),(R Z4864 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5488 u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6841 u28 28),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨(R Z3984 u76 76),(R Z7646 u28 28),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z548,(R Z5034 u109 109),Z548,Z548⟩,⟨Z1725,Z5715,Z1725,Z1725⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4224 u109 109)⟩,⟨⟨(R u1 Z814 1),(R (R Z5174 u84 84) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨Z3506,(R Z7147 u98 98),Z3506,Z3506⟩,Z4489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4777 u76 76) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5369 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2538 121),Z6743,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3778,Z7489,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4905 u84 84) u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u96 Z1427 96),(R Z5535 u112 112),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u127 (R u119 Z2862 119) 127),(R (R Z6879 u52 52) u108 108),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,⟨(R Z4030 u76 76),(R Z7754 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨Z615,(R (R Z5074 u84 84) u90 90),Z615,Z615⟩,⟨(R Z1814 u103 103),(R Z5768 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z3353,Z7040,Z3353,Z3353⟩,(R Z4276 u90 90)⟩,⟨⟨Z866,Z5210,Z866,Z866⟩,⟨(R u56 Z2050 56),(R Z6342 u52 52),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3545,Z7222,Z3545,Z3545⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4655 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,Z5266,Z932,Z932⟩,⟨Z2160,(R Z6486 u52 52),Z2160,Z2160⟩,⟨Z3620,Z7300,Z3620,Z3620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4806 u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5408 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2611 u98 98),Z6787,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3833,(R (R Z7542 u98 98) u108 108),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z431 65),(R Z4947 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,Z5657,Z1564,Z1564⟩,⟨(R u121 Z2953 121),(R Z6909 u98 98),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4124 u84 84)⟩,⟨⟨Z683,(R (R Z5107 u84 84) u109 109),Z683,Z683⟩,⟨(R Z1869 u108 108),(R Z5845 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3420,Z7077,Z3420,Z3420⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4735 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5308,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2257,(R Z6666 u52 52),Z2257,Z2257⟩,⟨Z3675,(R Z7328 u108 108),Z3675,Z3675⟩⟩,⟨⟨Z295,(R Z4843 u76 76),Z295,Z295⟩,⟨(R u57 Z1242 57),(R Z5457 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u119 Z2658 119),(R Z6810 u98 98),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3875,(R (R Z7601 u95 95) u108 108),Z3875,Z3875⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4995 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),(R Z5688 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3071,Z6939,Z3071,Z3071⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z716 7),(R Z5146 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨Z3458,Z7102,Z3458,Z3458⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5353 u90 90),Z1072,Z1072⟩,⟨(R u126 Z2394 126),Z6731,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3737,(R Z7413 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4878 u76 76) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1359,Z5494,Z1359,Z1359⟩,⟨(R u119 Z2749 119),(R (R Z6852 u95 95) u108 108),(R u119 Z2749 119),(R u119 Z2749 119)⟩,⟨(R Z3992 u76 76),Z7673,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z555,Z5052,Z555,Z555⟩,⟨Z1735,(R Z5732 u112 112),Z1735,Z1735⟩,⟨Z3317,(R Z6988 u108 108),Z3317,Z3317⟩,Z4239⟩,⟨⟨(R u1 Z828 1),(R Z5188 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1974,Z6150,Z1974,Z1974⟩,⟨Z3515,Z7158,Z3515,Z3515⟩,Z4531⟩⟩,⟨⟨⟨Z162,(R (R Z4784 u76 76) u90 90),Z162,Z162⟩,⟨Z1108,(R Z5376 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,Z7494,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z368 71),(R Z4911 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,Z5549,Z1461,Z1461⟩,⟨(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),Z6887,(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64)⟩,⟨(R Z4044 u76 76),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨Z631,(R (R (R Z5080 u84 84) u90 90) u109 109),Z631,Z631⟩,⟨Z1822,Z5774,Z1822,Z1822⟩,⟨Z3372,(R Z7044 u95 95),Z3372,Z3372⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z875,(R Z5215 u112 112),Z875,Z875⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6370 u98 98),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3563,(R Z7240 u98 98),Z3563,Z3563⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4666 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5272,Z943,Z943⟩,⟨(R (R Z2186 u98 98) u108 108),Z6514,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3641,Z7307,Z3641,Z3641⟩⟩,⟨⟨Z266,(R Z4815 u76 76),Z266,Z266⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5423 u109 109),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6794,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3854,(R Z7568 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z453,Z4955,Z453,Z453⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5664 u109 109),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6919,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4130 u84 84)⟩,⟨⟨Z692,(R Z5128 u84 84),Z692,Z692⟩,⟨Z1876,Z5954,Z1876,Z1876⟩,⟨Z3427,Z7084,Z3427,Z3427⟩,(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4744 u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R (R Z5319 u90 90) u109 109),Z1023,Z1023⟩,⟨Z2261,(R (R Z6694 u52 52) u108 108),Z2261,Z2261⟩,⟨Z3691,(R (R Z7358 u28 28) u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4852 u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),(R Z5466 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2700,(R Z6816 u52 52),Z2700,Z2700⟩,⟨Z3879,Z7613,Z3879,Z3879⟩⟩,⟨⟨Z514,Z5007,Z514,Z514⟩,⟨(R u65 Z1700 65),Z5694,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6949 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4184 u84 84)⟩,⟨⟨Z771,(R Z5152 u84 84),Z771,Z771⟩,⟨(R (R Z1945 u46 46) u54 54),Z6030,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3472,Z7123,Z3472,Z3472⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4766 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5358 u90 90),Z1076,Z1076⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6735,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3758,(R Z7419 u108 108),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4885 u76 76) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,Z5522,Z1370,Z1370⟩,⟨(R Z2770 u125 125),(R (R Z6859 u98 98) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R Z4006 u76 76),(R (R Z7728 u52 52) u108 108),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨Z564,(R Z5062 u84 84),Z564,Z564⟩,⟨Z1771,Z5738,Z1771,Z1771⟩,⟨Z3323,(R Z6996 u28 28),Z3323,Z3323⟩,(R Z4258 u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z5198 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z6226 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3522,Z7189,Z3522,Z3522⟩,Z4540⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4789 u76 76) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1121,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1121,Z1121⟩,⟨Z2556,(R Z6755 u95 95),Z2556,Z2556⟩,⟨Z3801,(R Z7503 u95 95),Z3801,Z3801⟩⟩,⟨⟨Z387,(R Z4919 u84 84),Z387,Z387⟩,⟨Z1490,(R Z5562 u109 109),Z1490,Z1490⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6891 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨Z4064,(R Z7798 u98 98),Z4064,Z4064⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5084 u84 84) u90 90),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1829,Z5784,Z1829,Z1829⟩,⟨Z3378,(R Z7060 u98 98),Z3378,Z3378⟩,(R Z4291 u90 90)⟩,⟨⟨Z884,Z5229,Z884,Z884⟩,⟨(R u57 Z2089 57),(R Z6394 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3569,(R (R Z7253 u28 28) u108 108),Z3569,Z3569⟩,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4676,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5286 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u111 (R u107 Z2228 107) 111),(R (R Z6586 u95 95) u108 108),(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3647,(R Z7311 u95 95),Z3647,Z3647⟩⟩,⟨⟨Z270,(R Z4820 u76 76),Z270,Z270⟩,⟨Z1182,Z5444,Z1182,Z1182⟩,⟨Z2642,(R Z6798 u98 98),Z2642,Z2642⟩,⟨Z3861,(R Z7586 u52 52),Z3861,Z3861⟩⟩,⟨⟨Z461,Z4961,Z461,Z461⟩,⟨(R u96 Z1644 96),Z5668,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6925,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4149 u84 84)⟩,⟨⟨Z700,(R Z5134 u84 84),Z700,Z700⟩,⟨Z1893,Z5974,Z1893,Z1893⟩,⟨Z3437,Z7090,Z3437,Z3437⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4751 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,(R Z5325 u90 90),Z1032,Z1032⟩,⟨Z2313,Z6717,Z2313,Z2313⟩,⟨Z3710,Z7398,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z317 7),(R Z4857 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),Z5471,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2716 u84 84),Z6832,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z3974 u76 76),Z7637,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨(R Z519 u43 43),Z5016,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1706 u98 98),(R Z5710 u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6955 u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4211⟩,⟨⟨(R Z783 u32 32),(R (R Z5166 u84 84) u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1954,Z6074,Z1954,Z1954⟩,⟨Z3500,(R (R Z7133 u28 28) u108 108),Z3500,Z3500⟩,Z4469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z5365 u90 90) u109 109),Z1088,Z1088⟩,⟨(R u57 Z2509 57),(R Z6739 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3763,(R Z7440 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z343 7),(R Z4892 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1390 u95 95) u123 123),Z5527,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u126 Z2815 126),(R Z6867 u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4020 u76 76) u109 109),(R (R Z7742 u28 28) u98 98),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨Z599,(R Z5067 u84 84),Z599,Z599⟩,⟨(R Z1790 u43 43),Z5748,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z3335,(R (R Z7032 u52 52) u108 108),Z3335,Z3335⟩,(R Z4272 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5203 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2041,Z6298,Z2041,Z2041⟩,⟨Z3530,Z7203,Z3530,Z3530⟩,(R Z4563 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4794 u76 76) u90 90),Z194,Z194⟩,⟨Z1126,(R (R Z5395 u90 90) u109 109),Z1126,Z1126⟩,⟨(R Z2585 u54 54),Z6766,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3808,(R Z7513 u95 95),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R Z5568 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4092 u109 109),(R (R Z7810 u52 52) u98 98),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨Z657,(R Z5091 u84 84),Z657,Z657⟩,⟨(R Z1844 u52 52),(R (R Z5821 u109 109) u112 112),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3385,(R Z7064 u108 108),Z3385,Z3385⟩,(R Z4296 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5250 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R Z6410 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3589,(R Z7274 u108 108),Z3589,Z3589⟩,(R Z4636 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4651 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5260 u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2151,(R Z6434 u108 108),Z2151,Z2151⟩,⟨Z3610,Z7294,Z3610,Z3610⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4802 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5403 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2607 u98 98),Z6782,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3829,(R Z7525 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z427 65),(R Z4942 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5653,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6903,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4116,(R (R Z7844 u52 52) u108 108),Z4116,Z4116⟩⟩,⟨⟨Z679,(R Z5097 u84 84),Z679,Z679⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5838 u112 112),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z3413,(R Z7074 u98 98),Z3413,Z3413⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R Z5296 u112 112),Z973,Z973⟩,⟨Z2254,(R (R Z6622 u52 52) u98 98),Z2254,Z2254⟩,⟨Z3665,(R Z7322 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z292,(R Z4839 u76 76),Z292,Z292⟩,⟨(R (R Z1231 u84 84) u120 120),Z5452,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u119 Z2651 119),(R Z6804 u52 52),(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3868,(R Z7592 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4977,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5683 u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u57 Z3020 57),Z6933,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u7 Z707 7),(R Z5142 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1922 u109 109),(R Z5994 u95 95),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3447,(R Z7098 u95 95),Z3447,Z3447⟩,Z4384⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4757 u76 76) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z5335 u90 90),Z1058,Z1058⟩,⟨(R (R Z2321 u47 47) u61 61),Z6725,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3729,Z7406,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z328 71),(R Z4866 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,(R Z5489 u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6843 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7647 u28 28),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨Z550,(R Z5040 u112 112),Z550,Z550⟩,⟨Z1726,(R Z5726 u109 109),Z1726,Z1726⟩,⟨(R u126 Z3208 126),Z6976,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4227 u112 112)⟩,⟨⟨(R u1 Z817 1),(R (R Z5176 u84 84) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u98 98),Z6118,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z3509,(R (R Z7148 u98 98) u108 108),Z3509,Z3509⟩,Z4491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5371 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2541 121),(R Z6744 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,Z7490,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z365 71),(R Z4906 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5540,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6884,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,⟨(R Z4041 u76 76),(R (R Z7757 u28 28) u52 52),(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨Z618,(R (R Z5076 u84 84) u90 90),Z618,Z618⟩,⟨Z1818,(R Z5769 u112 112),Z1818,Z1818⟩,⟨Z3355,Z7041,Z3355,Z3355⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z869,Z5211,Z869,Z869⟩,⟨Z2052,Z6350,Z2052,Z2052⟩,⟨Z3546,(R Z7223 u108 108),Z3546,Z3546⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4658 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5269 u109 109),Z938,Z938⟩,⟨(R Z2161 u46 46),(R Z6494 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3632,Z7301,Z3632,Z3632⟩⟩,⟨⟨Z247,(R Z4807 u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5410 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2612 u98 98),Z6788,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3835,(R Z7557 u108 108),Z3835,Z3835⟩⟩,⟨⟨Z436,(R Z4948 u90 90),Z436,Z436⟩,⟨Z1565,Z5658,Z1565,Z1565⟩,⟨(R u121 Z2961 121),Z6911,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z685,(R (R Z5108 u84 84) u112 112),Z685,Z685⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5848 u112 112),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z3422,(R Z7078 u108 108),Z3422,Z3422⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4736 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5315 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2258,(R Z6673 u108 108),Z2258,Z2258⟩,⟨Z3677,(R Z7330 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z296,(R Z4844 u76 76),Z296,Z296⟩,⟨(R u57 Z1245 57),Z5458,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2663 u123 123),Z6811,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3876,(R Z7605 u98 98),Z3876,Z3876⟩⟩,⟨⟨(R Z491 u90 90),Z4996,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1666 1),(R Z5689 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6940,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5149 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,(R Z6014 u108 108),Z1928,Z1928⟩,⟨Z3469,(R Z7103 u108 108),Z3469,Z3469⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4762 u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,(R (R Z5355 u90 90) u109 109),Z1073,Z1073⟩,⟨(R (R Z2396 u109 109) u112 112),Z6732,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3738,(R Z7415 u98 98),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4881 u76 76) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),Z5497,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u119 Z2757 119),(R Z6856 u98 98),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨(R Z3996 u76 76),(R (R Z7683 u52 52) u108 108),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z557,(R (R Z5057 u84 84) u90 90),Z557,Z557⟩,⟨Z1736,(R Z5733 u112 112),Z1736,Z1736⟩,⟨Z3318,(R Z6990 u52 52),Z3318,Z3318⟩,Z4248⟩,⟨⟨(R u65 Z840 65),(R Z5193 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u98 98),(R Z6154 u108 108),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z3517,(R Z7163 u108 108),Z3517,Z3517⟩,Z4532⟩⟩,⟨⟨⟨Z163,(R (R Z4785 u76 76) u90 90),Z163,Z163⟩,⟨Z1115,(R Z5377 u90 90),Z1115,Z1115⟩,⟨(R u121 Z2548 121),Z6752,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,(R Z7497 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4913 u84 84) u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5559 u109 109) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),Z6888,(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64)⟩,⟨Z4056,(R (R Z7778 u95 95) u108 108),Z4056,Z4056⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z5081 u84 84) u90 90) u112 112),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1823,Z5775,Z1823,Z1823⟩,⟨Z3373,(R Z7049 u108 108),Z3373,Z3373⟩,(R (R Z4287 u90 90) u112 112)⟩,⟨⟨Z877,Z5216,Z877,Z877⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6374,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3564,Z7241,Z3564,Z3564⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4667 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z5273,Z958,Z958⟩,⟨(R Z2187 u98 98),(R Z6518 u108 108),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3642,Z7308,Z3642,Z3642⟩⟩,⟨⟨Z267,(R Z4816 u76 76),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5424 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2637 u52 52),Z6795,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3858,(R Z7578 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z454,Z4956,Z454,Z454⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5665 u112 112),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2965,(R Z6922 u28 28),Z2965,Z2965⟩,(R Z4131 u84 84)⟩,⟨⟨Z693,(R (R Z5130 u84 84) u109 109),Z693,Z693⟩,⟨Z1879,Z5958,Z1879,Z1879⟩,⟨Z3428,(R Z7086 u95 95),Z3428,Z3428⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z4745 u76 76),Z35,Z35⟩,⟨Z1025,(R (R Z5320 u90 90) u112 112),Z1025,Z1025⟩,⟨Z2262,Z6713,Z2262,Z2262⟩,⟨Z3696,(R (R Z7360 u28 28) u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z306 7),(R Z4853 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2706,Z6818,Z2706,Z2706⟩,⟨Z3881,(R Z7614 u108 108),Z3881,Z3881⟩⟩,⟨⟨(R Z515 u43 43),Z5010,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z6951 u98 98),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z779 u32 32),(R Z5153 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6046,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3491,(R Z7124 u108 108),Z3491,Z3491⟩,Z4414⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4768 u76 76) u90 90),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1077,(R Z5359 u90 90),Z1077,Z1077⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6736,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3759,(R Z7436 u98 98),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4887 u76 76) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5524 u109 109),Z1375,Z1375⟩,⟨(R u126 Z2803 126),(R (R Z6861 u52 52) u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4010 u76 76),(R (R (R Z7737 u28 28) u95 95) u108 108),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R Z567 u28 28),(R Z5063 u84 84),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R Z1787 u43 43),Z5739,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z3326,(R (R Z6997 u28 28) u108 108),Z3326,Z3326⟩,(R Z4260 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5200 u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z6238,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3524,(R Z7192 u28 28),Z3524,Z3524⟩,Z4548⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4791 u76 76) u90 90) u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1123,(R (R Z5391 u90 90) u109 109),Z1123,Z1123⟩,⟨Z2560,(R Z6760 u108 108),Z2560,Z2560⟩,⟨Z3803,(R Z7508 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z389 1),(R Z4921 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5564 u109 109),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u57 Z2935 57),(R Z6892 u95 95),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4068,(R (R Z7799 u98 98) u108 108),Z4068,Z4068⟩⟩,⟨⟨Z652,(R (R Z5086 u84 84) u90 90),Z652,Z652⟩,⟨Z1831,(R (R Z5817 u109 109) u112 112),Z1831,Z1831⟩,⟨Z3380,Z7061,Z3380,Z3380⟩,(R Z4292 u90 90)⟩,⟨⟨Z887,Z5233,Z887,Z887⟩,⟨(R u57 Z2100 57),Z6402,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3570,(R (R Z7261 u95 95) u108 108),Z3570,Z3570⟩,(R Z4628 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5290 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z2230 107),(R (R Z6594 u52 52) u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3649,(R Z7312 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z287,(R Z4821 u76 76),Z287,Z287⟩,⟨(R u56 Z1195 56),(R Z5446 u109 109),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2643,Z6799,Z2643,Z2643⟩,⟨Z3862,(R (R Z7588 u28 28) u95 95),Z3862,Z3862⟩⟩,⟨⟨Z462,Z4964,Z462,Z462⟩,⟨(R u96 Z1646 96),Z5670,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6926,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4150 u84 84)⟩,⟨⟨Z701,(R Z5136 u84 84),Z701,Z701⟩,⟨Z1894,Z5978,Z1894,Z1894⟩,⟨Z3439,(R Z7091 u108 108),Z3439,Z3439⟩,Z4355⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5328 u90 90),Z1041,Z1041⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6718,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3712,Z7400,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4861 u76 76) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5481 u109 109) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6835 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z3976 u76 76),Z7638,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u107 Z535 107),Z5019,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1713,Z5711,Z1713,Z1713⟩,⟨(R u126 Z3204 126),(R Z6957 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4213⟩,⟨⟨(R u96 Z798 96),(R (R Z5170 u84 84) u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1959,Z6081,Z1959,Z1959⟩,⟨Z3501,(R (R Z7141 u95 95) u108 108),Z3501,Z3501⟩,Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4773 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5366 u90 90) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2512 57),(R Z6740 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3764,(R Z7448 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u71 Z361 71),(R Z4896 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1391 u123 123),Z5528,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2816 126),Z6869,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4022 u76 76) u112 112),(R (R Z7743 u28 28) u98 98),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨Z603,(R Z5068 u84 84),Z603,Z603⟩,⟨(R u107 Z1793 107),(R (R Z5761 u109 109) u112 112),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z3337,Z7037,Z3337,Z3337⟩,(R Z4273 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z5204 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u56 Z2042 56),Z6306,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3531,Z7204,Z3531,Z3531⟩,(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4795 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R Z5397 u90 90) u112 112),Z1127,Z1127⟩,⟨(R (R Z2586 u52 52) u54 54),Z6768,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3823,(R Z7514 u98 98),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5570 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4098,(R (R (R Z7813 u52 52) u98 98) u108 108),Z4098,Z4098⟩⟩,⟨⟨Z663,(R Z5092 u84 84),Z663,Z663⟩,⟨Z1850,(R Z5823 u109 109),Z1850,Z1850⟩,⟨Z3386,Z7068,Z3386,Z3386⟩,(R Z4299 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5251 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),(R Z6414 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3595,Z7278,Z3595,Z3595⟩,(R Z4642 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4652 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5261 u112 112),Z917,Z917⟩,⟨(R Z2157 u46 46),(R Z6442 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3611,(R Z7297 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4803 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5404 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2608,(R Z6783 u28 28),Z2608,Z2608⟩,⟨Z3830,(R (R Z7529 u28 28) u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4945 u90 90) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5655 u109 109),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2951 121),Z6905,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4122 u84 84)⟩,⟨⟨Z680,(R Z5100 u84 84),Z680,Z680⟩,⟨(R Z1867 u98 98),(R Z5839 u112 112),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z3415,Z7075,Z3415,Z3415⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4733 u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5301,Z976,Z976⟩,⟨Z2255,(R Z6638 u108 108),Z2255,Z2255⟩,⟨Z3671,(R Z7324 u98 98),Z3671,Z3671⟩⟩,⟨⟨Z293,(R (R Z4841 u76 76) u109 109),Z293,Z293⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨(R u119 Z2652 119),Z6807,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3873,(R (R Z7593 u28 28) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R Z488 u76 76),Z4992,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5685 u109 109),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 Z3022 57),Z6935,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u7 Z710 7),(R Z5143 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z5998 u98 98),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z3454,(R Z7099 u98 98),Z3454,Z3454⟩,(R Z4391 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4758 u76 76) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R Z5338 u90 90),Z1064,Z1064⟩,⟨(R u126 Z2391 126),Z6726,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3733,(R Z7407 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R Z4876 u76 76) u109 109) u112 112),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1352,(R Z5490 u112 112),Z1352,Z1352⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z6844 u28 28) u108 108),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨(R (R Z3988 u76 76) u90 90),(R (R Z7648 u28 28) u108 108),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨Z551,Z5042,Z551,Z551⟩,⟨Z1729,(R Z5728 u109 109),Z1729,Z1729⟩,⟨(R u126 Z3209 126),(R Z6978 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4228 u112 112)⟩,⟨⟨(R u1 Z819 1),(R Z5181 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1972 u98 98),Z6126,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z3510,Z7153,Z3510,Z3510⟩,Z4492⟩⟩,⟨⟨⟨Z141,(R Z4779 u76 76),Z141,Z141⟩,⟨Z1103,(R (R Z5374 u90 90) u109 109),Z1103,Z1103⟩,⟨(R u121 Z2542 121),Z6749,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,(R Z7491 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z366 71),(R Z4909 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,(R Z5543 u109 109),Z1447,Z1447⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6885,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,⟨(R Z4042 u76 76),(R (R Z7759 u28 28) u108 108),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z620,(R (R Z5077 u84 84) u90 90),Z620,Z620⟩,⟨Z1819,(R Z5770 u112 112),Z1819,Z1819⟩,⟨Z3357,Z7042,Z3357,Z3357⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z871,Z5212,Z871,Z871⟩,⟨Z2069,Z6358,Z2069,Z2069⟩,⟨Z3547,Z7227,Z3547,Z3547⟩,Z4581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4659 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5270 u112 112),Z940,Z940⟩,⟨(R Z2162 u46 46),(R Z6502 u98 98),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3633,Z7302,Z3633,Z3633⟩⟩,⟨⟨Z261,(R Z4811 u76 76),Z261,Z261⟩,⟨(R u71 Z1158 71),(R Z5413 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2613,(R Z6789 u108 108),Z2613,Z2613⟩,⟨Z3837,(R Z7559 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z440,(R Z4950 u90 90),Z440,Z440⟩,⟨(R Z1574 u32 32),Z5659,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2962 121),Z6912,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z689,(R Z5113 u84 84),Z689,Z689⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨Z3424,Z7082,Z3424,Z3424⟩,(R Z4339 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4737 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5316 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2259,(R Z6681 u52 52),Z2259,Z2259⟩,⟨Z3679,(R Z7333 u28 28),Z3679,Z3679⟩⟩,⟨⟨Z297,(R Z4845 u76 76),Z297,Z297⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2694,Z6813,Z2694,Z2694⟩,⟨Z3877,(R Z7607 u98 98),Z3877,Z3877⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5000,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z5691 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6941,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z5150 u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R Z6022 u52 52),Z1931,Z1931⟩,⟨Z3470,Z7107,Z3470,Z3470⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4763 u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,(R (R Z5356 u90 90) u112 112),Z1074,Z1074⟩,⟨Z2472,Z6733,Z2472,Z2472⟩,⟨Z3739,Z7417,Z3739,Z3739⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4883 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z5501,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u119 Z2758 119),(R Z6857 u98 98),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨(R Z4002 u76 76),(R (R Z7695 u28 28) u52 52),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨Z559,(R Z5058 u84 84),Z559,Z559⟩,⟨Z1738,(R Z5734 u112 112),Z1738,Z1738⟩,⟨Z3319,(R (R Z6993 u28 28) u98 98),Z3319,Z3319⟩,(R Z4254 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5196 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1976 u98 98),(R Z6162 u52 52),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3519,(R (R Z7168 u52 52) u108 108),Z3519,Z3519⟩,Z4535⟩⟩,⟨⟨⟨Z164,(R (R Z4787 u76 76) u90 90),Z164,Z164⟩,⟨Z1118,(R Z5378 u90 90),Z1118,Z1118⟩,⟨(R u121 Z2550 121),Z6753,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3787,(R Z7499 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4914 u84 84) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5560 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z6889,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩,⟨(R Z4058 u90 90),(R Z7782 u95 95),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5082 u84 84) u90 90),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨Z3375,Z7054,Z3375,Z3375⟩,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨Z879,Z5220,Z879,Z879⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6382,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3566,Z7243,Z3566,Z3566⟩,(R (R Z4623 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4668 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z5275,Z961,Z961⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6526 u52 52),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3644,Z7309,Z3644,Z3644⟩⟩,⟨⟨Z268,(R (R Z4818 u76 76) u109 109),Z268,Z268⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5425,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2638 u52 52) u55 55),(R Z6796 u28 28),(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,⟨Z3859,Z7581,Z3859,Z3859⟩⟩,⟨⟨Z456,(R Z4959 u112 112),Z456,Z456⟩,⟨(R Z1579 u63 63),Z5666,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6923 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4142 u84 84)⟩,⟨⟨Z696,(R (R Z5131 u84 84) u112 112),Z696,Z696⟩,⟨Z1885,Z5966,Z1885,Z1885⟩,⟨Z3430,(R Z7087 u98 98),Z3430,Z3430⟩,Z4346⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4746 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,(R Z5321 u90 90),Z1028,Z1028⟩,⟨(R Z2264 u43 43),Z6715,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3707,Z7383,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z315 7),(R Z4854 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z5468,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6825 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z3903 u84 84),(R Z7623 u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R Z517 u43 43),(R Z5014 u112 112),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1703 65),Z5700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),Z6953,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,(R Z4192 u90 90)⟩,⟨⟨Z780,(R Z5155 u84 84),Z780,Z780⟩,⟨(R (R Z1949 u46 46) u54 54),Z6050,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3495,(R (R Z7128 u28 28) u95 95),Z3495,Z3495⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4769 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5361 u90 90),Z1079,Z1079⟩,⟨(R (R Z2480 u46 46) u64 64),Z6737,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3760,Z7437,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z341 7),(R Z4889 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5525 u112 112),Z1381,Z1381⟩,⟨(R u126 Z2806 126),Z6864,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4012 u76 76),(R (R (R Z7739 u28 28) u52 52) u95 95),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z5065 u84 84) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨Z3328,(R (R Z6999 u28 28) u52 52),Z3328,Z3328⟩,(R Z4270 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z5201 u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2030,Z6245,Z2030,Z2030⟩,⟨Z3527,(R Z7198 u108 108),Z3527,Z3527⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4792 u76 76) u90 90) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1124,(R (R Z5392 u90 90) u109 109),Z1124,Z1124⟩,⟨(R (R Z2581 u52 52) u54 54),Z6764,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3805,(R Z7510 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z392 1),Z4923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5566 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u57 Z2936 57),(R Z6893 u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4082,(R (R Z7801 u52 52) u98 98),Z4082,Z4082⟩⟩,⟨⟨Z653,(R Z5088 u84 84),Z653,Z653⟩,⟨Z1833,(R (R Z5818 u109 109) u112 112),Z1833,Z1833⟩,⟨Z3382,Z7062,Z3382,Z3382⟩,(R Z4294 u90 90)⟩,⟨⟨Z897,Z5247,Z897,Z897⟩,⟨(R u57 Z2102 57),Z6406,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3572,(R Z7266 u98 98),Z3572,Z3572⟩,(R Z4631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5292 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u111 (R u107 Z2233 107) 111),(R Z6602 u98 98),(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨Z3651,Z7314,Z3651,Z3651⟩⟩,⟨⟨Z288,(R Z4822 u76 76),Z288,Z288⟩,⟨(R Z1203 u32 32),(R Z5447 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u119 Z2645 119),Z6800,(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3863,(R (R Z7589 u28 28) u98 98),Z3863,Z3863⟩⟩,⟨⟨Z464,Z4967,Z464,Z464⟩,⟨(R u96 Z1649 96),(R (R Z5680 u109 109) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6927,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4151 u84 84)⟩,⟨⟨Z702,(R Z5138 u84 84),Z702,Z702⟩,⟨Z1903,Z5982,Z1903,Z1903⟩,⟨Z3443,Z7095,Z3443,Z3443⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4753 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5329 u90 90),Z1044,Z1044⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6719,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3713,(R Z7402 u95 95),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z319 71),(R Z4862 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5482 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6837 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7639 u108 108),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5029 u109 109) u112 112),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4215⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z5172 u84 84) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1960,Z6082,Z1960,Z1960⟩,⟨Z3503,(R Z7145 u98 98),Z3503,Z3503⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1099 u54 54),(R Z5367 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R (R Z7449 u28 28) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z362 71),(R Z4899 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5530,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u126 Z2818 126),(R Z6874 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4026 u76 76),(R (R (R Z7746 u28 28) u52 52) u98 98),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨Z606,(R Z5071 u84 84),Z606,Z606⟩,⟨(R u107 Z1799 107),(R Z5762 u109 109),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z3351,Z7038,Z3351,Z3351⟩,(R Z4274 u90 90)⟩,⟨⟨Z859,(R Z5206 u90 90),Z859,Z859⟩,⟨(R u56 Z2044 56),Z6322,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3533,(R Z7211 u108 108),Z3533,Z3533⟩,Z4568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4797 u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R Z5398 u90 90) u112 112),Z1128,Z1128⟩,⟨Z2587,(R Z6771 u98 98),Z2587,Z2587⟩,⟨Z3826,Z7515,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z421 65),(R Z4937 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5575,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2945 57),(R Z6897 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4108,(R Z7823 u108 108),Z4108,Z4108⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5094 u84 84) u109 109),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1851,(R Z5826 u109 109),Z1851,Z1851⟩,⟨Z3388,Z7069,Z3388,Z3388⟩,(R Z4300 u90 90)⟩,⟨⟨(R Z913 u84 84),Z5252,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6418 u98 98),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3596,(R Z7283 u108 108),Z3596,Z3596⟩,(R Z4643 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25998 ok25998)
