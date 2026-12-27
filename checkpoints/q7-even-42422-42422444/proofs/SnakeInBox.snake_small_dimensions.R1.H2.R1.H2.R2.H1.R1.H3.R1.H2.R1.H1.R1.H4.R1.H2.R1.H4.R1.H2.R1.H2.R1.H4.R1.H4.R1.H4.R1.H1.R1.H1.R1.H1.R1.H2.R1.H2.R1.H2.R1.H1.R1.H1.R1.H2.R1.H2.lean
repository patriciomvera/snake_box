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
private def s28377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126453166161974) (lf 90117) (lf 90117)) (node (lf 55528088969221) (lf 1053958868151468072) (lf 55528088969221) (lf 55528088969221)) (node (lf 14698569923) (lf 1103496267847827476) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 891794095985967124) (lf 3178765) (lf 3178765))) (node (node (lf 1138699) (lf 112155286634520) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 136347495350324) (lf 3288719399) (lf 3288719399)) (node (lf 1826911) (lf 5903588682303826657288) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 6494001599448057430048) (lf 3391803) (lf 3391803))) (node (node (lf 14026940553) (lf 1035944469373550616) (lf 14026940553) (lf 14026940553)) (node (lf 97926090784102505085681668) (lf 1053954470104891446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 891787497708224520) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 1071957878195994672) (lf 3457383) (lf 3457383))) (node (node (lf 981870491076804746) (lf 8043735265026314502172) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1495237412451287052) (lf 8486529204579442917448) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449747505) (lf 1044931879968833548) (lf 7449747505) (lf 7449747505)) (lf 125353386082328))) (node (node (node (lf 1597573) (lf 1008916276754251848) (lf 1597573) (lf 1597573)) (node (lf 11208507526) (lf 918828887084269612) (lf 11208507526) (lf 11208507526)) (node (lf 14161600663) (lf 134701180977188) (lf 14161600663) (lf 14161600663)) (node (lf 3227927) (lf 8191102048734865047574) (lf 3227927) (lf 3227927))) (node (node (lf 81000833945388945089052676) (lf 1035922479140667416) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840803) (lf 1117002666804314164) (lf 3959840803) (lf 3959840803)) (node (lf 1827023) (lf 7305577260705321746440) (lf 1827023) (lf 1827023)) (node (lf 3342663) (lf 999887084515262496) (lf 3342663) (lf 3342663))) (node (node (lf 12013756563) (lf 900805692213231644) (lf 12013756563) (lf 12013756563)) (node (lf 1646665) (lf 1035953265466703926) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999238) (lf 6124985642184786214924) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3424627) (lf 108857557303364) (lf 3424627) (lf 3424627))) (node (node (lf 103914654638221) (lf 1008900880973791272) (lf 103914654638221) (lf 103914654638221)) (node (lf 6376005711) (lf 9150639015030982262860) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 6125012668180596998164) (lf 1859795) (lf 1859795)) (lf 9328558120))) (node (node (node (lf 1409392645) (lf 1117009265149542484) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1116987273641410604) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526426767385) (lf 134705745051690) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 828750302701420570) (lf 3162407) (lf 3162407))) (node (node (lf 139271) (lf 116553870131224) (lf 139271) (lf 139271)) (node (lf 172627285327898) (lf 1035947767908483124) (lf 172627285327898) (lf 172627285327898)) (node (lf 1013431976714698912) (lf 6051252706886319079432) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424597) (lf 936838887815807012) (lf 3424597) (lf 3424597))) (node (node (lf 954848892909928580) (lf 85765799706652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127557309112518) (lf 1008922871206674490) (lf 127557309112518) (lf 127557309112518)) (node (lf 61030076604459) (lf 675616914483101708) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 53328528793625) (lf 109955995058216) (lf 53328528793625) (lf 53328528793625)) (node (lf 16040714439) (lf 8486529217773582450784) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 8191075026037589147668) (lf 206716307161204) (lf 206716307161204)) (lf 94567328546860))) (node (node (node (lf 581639) (lf 1117021359777448042) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 8412697176895033917484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 999920078253867210) (lf 16442392644) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178801) (lf 7674593216869081333786) (lf 3178801) (lf 3178801))) (node (node (lf 1140957193) (lf 918844280247222296) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 119852807700534) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 828753600028393480) (lf 15772442819) (lf 15772442819)) (node (lf 3277151) (lf 936839987327434790) (lf 3277151) (lf 3277151))) (node (node (lf 18143619751945) (lf 1035913683047727132) (lf 18143619751945) (lf 18143619751945)) (node (lf 129206509478091) (lf 9150503904843137646664) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726061) (lf 720652910756888588) (lf 15906726061) (lf 15906726061)) (lf 94567328481304)) (node (node (lf 11208532131) (lf 981894675969933352) (lf 11208532131) (lf 11208532131)) (node (lf 8265082710607389065360) (lf 1103512759717183496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 8191102047635353419796) (lf 3187075) (lf 3187075)) (lf 125353386082356)))) (node (node (node (node (lf 155655) (lf 109960491499578) (lf 155655) (lf 155655)) (node (lf 125905692565667) (lf 1035947767908483112) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972369429) (lf 936833392740794394) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326221) (lf 6272586621870053474326) (lf 3326221) (lf 3326221))) (node (node (lf 614411) (lf 125351036780568) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 123151745237044) (lf 7449468967) (lf 7449468967)) (node (lf 12913153249393756454942) (lf 6493884492663606050824) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 7674593220167616217120) (lf 3522875) (lf 3522875))) (node (node (lf 7674638256168252833928) (lf 1117012562409111576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12027628456416746422278) (lf 1035944469373550646) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13208400238163494748198) (lf 7674737322161552801800) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457387) (lf 111063023042628) (lf 3457387) (lf 3457387))) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 121509793849485) (lf 9150620998433449492552) (lf 121509793849485) (lf 121509793849485)) (node (lf 24696717360) (lf 101164465717260) (lf 24696717360) (lf 24696717360)) (lf 85771235426332))) (node (node (node (lf 1204363) (lf 1035937874518523976) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 1026915279751774252) (lf 26940786663461) (lf 26940786663461)) (node (lf 14094483606) (lf 1103478676869480486) (lf 14094483606) (lf 14094483606)) (node (lf 3244315) (lf 7305703369191469744150) (lf 3244315) (lf 3244315))) (node (node (lf 95118293082253) (lf 109955995041816) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387172460461703188) (lf 1026932871938015284) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332689952801) (lf 6051207670890045292552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 1044926384021225508) (lf 3244363) (lf 3244363))) (node (node (lf 46731190509587) (lf 1008892084880736284) (lf 46731190509587) (lf 46731190509587)) (node (lf 48933703852103) (lf 918844280247222330) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071983720075411622) (lf 666609715228344332) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375481) (lf 999913472794427460) (lf 3375481) (lf 3375481))) (node (node (lf 8117288054694580748428) (lf 3624304680) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7449731147) (lf 8634085149367948017748) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 7453178241490100633620) (lf 991349) (lf 991349)) (lf 116553870016519))) (node (node (node (lf 4630683653) (lf 1026943869403299936) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 8412616112101741101100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 103972048137830297449857048) (lf 1103496269726875696) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863))) (node (node (lf 385031) (lf 126450682740760) (lf 385031) (lf 385031)) (node (lf 12684992669) (lf 1035951066443415604) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 720650711733633032) (lf 6913040483) (lf 6913040483)) (node (lf 3178841) (lf 828759099599880230) (lf 3178841) (lf 3178841))) (node (node (lf 116558702747780) (lf 981870486713958428) (lf 116558702747780) (lf 116558702747780)) (node (lf 127557309112456) (lf 1026943867054456890) (lf 127557309112456) (lf 127557309112456)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707)) (node (node (lf 10625756950164884652048) (lf 123151745204264) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436448841) (lf 9150639028225121796196) (lf 5436448841) (lf 5436448841)) (node (lf 16712106168) (lf 738671707312914452) (lf 16712106168) (lf 16712106168)) (lf 981879286095626284))) (node (node (node (lf 1630343) (lf 85765531074584) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 9150611975841031946284) (lf 97318390292621) (lf 97318390292621)) (node (lf 999919527894007962) (lf 134703462678598) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375413) (lf 1044928582373425178) (lf 3375413) (lf 3375413))) (node (node (lf 2214731785) (lf 1026930672914726936) (lf 2214731785) (lf 2214731785)) (node (lf 5570617411) (lf 918844280247222326) (lf 5570617411) (lf 5570617411)) (node (lf 1603345245797105732) (lf 747672310840082440) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440993) (lf 7674755353052736733222) (lf 3440993) (lf 3440993))) (node (node (lf 1269787) (lf 954848888547131420) (lf 1269787) (lf 1269787)) (node (lf 8043708269824413548682) (lf 8486457146985404858440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1067481769849749676) (lf 720652912099065868) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 9328574488)) (node (node (lf 11476983971) (lf 1117002666804314152) (lf 11476983971) (lf 11476983971)) (node (lf 1008921229187940496) (lf 747674511809495052) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3260675) (lf 7453277320681902964756) (lf 3260675) (lf 3260675)) (lf 128652189450292)))) (node (node (node (node (lf 286739) (lf 128652189450298) (lf 286739) (lf 286739)) (node (lf 125355399856260) (lf 1053965465221333032) (lf 125355399856260) (lf 125355399856260)) (node (lf 12544308436063486623764) (lf 134702523744288) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260687) (lf 720658408315027478) (lf 3260687) (lf 3260687))) (node (node (lf 1663115) (lf 94561490010136) (lf 1663115) (lf 1663115)) (node (lf 3288670225) (lf 136347495383092) (lf 3288670225) (lf 3288670225)) (node (lf 123710025195727) (lf 5534689829625983565832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 7305703374689027883040) (lf 3195205) (lf 3195205))) (node (node (lf 1812127763) (lf 1035953265466703896) (lf 1812127763) (lf 1812127763)) (node (lf 12027736546106338197510) (lf 1026940568519524406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608643239) (lf 936823495189987336) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375473) (lf 936859785516154954) (lf 3375473) (lf 3375473))) (node (node (lf 1279039888305635340) (lf 9150620974244193681436) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 990906280989769868) (lf 8412670172889455689804) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974931) (lf 5682272796012252938260) (lf 974931) (lf 974931)) (lf 85771235573788))) (node (node (node (lf 1597587) (lf 1026932874555457612) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 94561892745260) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 66526963769429) (lf 1103490771497566246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 999900282413105174) (lf 3522845) (lf 3522845))) (node (node (lf 112711552835717) (lf 123151745187864) (lf 112711552835717) (lf 112711552835717)) (node (lf 1396180759362289702) (lf 981901273039798324) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1585320401457250336) (lf 675614715459846152) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490125) (lf 828759099465662500) (lf 3490125) (lf 3490125))) (node (node (lf 46732801155093) (lf 774704901304713244) (lf 46732801155093) (lf 46732801155093)) (node (lf 44535120437257) (lf 1026930672914726970) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 666609716570521612) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473785) (lf 127558247759940) (lf 3473785) (lf 3473785))) (node (node (lf 8117414157133615890572) (lf 116553870114856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027448523) (lf 9150621005030519259220) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 6125039689778361270292) (lf 2040053) (lf 2040053)) (lf 119855827861544))) (node (node (node (lf 11074084997) (lf 1053965467436007520) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575370) (lf 7822338316140471222316) (lf 128654404575370) (lf 128654404575370)) (node (lf 1558297154224275482) (lf 16443179076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522857) (lf 828752501724708890) (lf 3522857) (lf 3522857))) (node (node (lf 81605370723245044590002182) (lf 112155286781976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515697) (lf 1053967664244621364) (lf 1515697) (lf 1515697)) (node (lf 7181459523) (lf 6272631650169745866760) (lf 7181459523) (lf 7181459523)) (node (lf 3359067) (lf 891813892429758502) (lf 3359067) (lf 3359067))) (node (node (lf 10256524826167014998022) (lf 1053928081825628188) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 50032947060803) (lf 1117018059967332410) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411765419) (lf 7305604284502109274124) (lf 131407411765419) (lf 131407411765419)) (lf 109960223064075)) (node (node (lf 123705863938193) (lf 109955995090984) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912858317001) (lf 1103473177297993736) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007229) (lf 738671708655091732) (lf 2007229) (lf 2007229)) (lf 9328574516))) (node (node (node (lf 79791760533807327459983364) (lf 1026906483658555416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 109955995058228) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853149) (lf 114357061746768) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 127555698114586) (lf 3506485) (lf 3506485))) (node (node (lf 5436088337) (lf 954875276826345496) (lf 5436088337) (lf 5436088337)) (node (lf 14161633475) (lf 1026930672914726966) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132963) (lf 828759097586614280) (lf 130307766132963) (lf 130307766132963)) (node (lf 3391845) (lf 7674638261661448142890) (lf 3391845) (lf 3391845))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 8634058124478159274122) (lf 8412697192288196706376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 7674584201973245181964) (lf 7449960495) (lf 7449960495)) (lf 112159246352408)) (node (node (lf 15235113123) (lf 1026932871938015272) (lf 15235113123) (lf 15235113123)) (node (lf 6107586579) (lf 1103496267310956556) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 936849887495585812) (lf 3514795) (lf 3514795)) (lf 112159514787894)))) (node (node (node (node (lf 1106053) (lf 918844284475113544) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 1117019159478976552) (lf 56628540153895) (lf 56628540153895)) (node (lf 134154714497172) (lf 134702523777060) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195157) (lf 738672808166719510) (lf 3195157) (lf 3195157))) (node (node (lf 24740957888517) (lf 918828887084204056) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466419) (lf 1008916274136809524) (lf 1466419) (lf 1466419)) (node (lf 15101321423) (lf 6124985639985762959368) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 101165807894560) (lf 3211591) (lf 3211591))) (node (node (lf 14161191059) (lf 1117021358502264856) (lf 14161191059) (lf 14161191059)) (node (lf 15503794375) (lf 1026943867054456886) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 5534689831825006821388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3482023) (lf 15570763864) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 900814488306286632) (lf 88521223397517) (lf 88521223397517)) (node (lf 1062970472298815628) (lf 8412724216084984234060) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 679987) (lf 6493929535256949604372) (lf 679987) (lf 679987)) (lf 1053928084040663068))) (node (node (node (lf 872488965) (lf 1008922874092453972) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 1008900880973873196) (lf 1400875) (lf 1400875)) (node (lf 66526426865689) (lf 1103512761730449446) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277089) (lf 7674755344256643710998) (lf 3277089) (lf 3277089))) (node (node (lf 7527046280383705464964) (lf 136347495333912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 2031801) (lf 1053958868151468084) (lf 2031801) (lf 2031801)) (node (lf 123710025113761) (lf 6125012661583527231496) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260753) (lf 1044931881579446308) (lf 3260753) (lf 3260753))) (node (node (lf 83417800140907063963435012) (lf 8043555121041219354652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 128107132035271) (lf 981896874993221690) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 5682272791614206427148) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3219847) (lf 127556637098054) (lf 3219847) (lf 3219847))) (node (node (lf 2080595991) (lf 126450682724392) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 8486529214475047567450) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7305631310497920057364) (lf 8121147447) (lf 8121147447)) (lf 126453166161960))) (node (node (node (lf 1105927) (lf 1053967666459263076) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 8265096202707324796972) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510733373595) (lf 16443572408) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326251) (lf 738675007189975066) (lf 3326251) (lf 3326251))) (node (node (lf 1695883) (lf 125351036928024) (lf 1695883) (lf 1695883)) (node (lf 12685090977) (lf 1117021358502264884) (lf 12685090977) (lf 12685090977)) (node (lf 15369789603) (lf 7674584199774221926408) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 999900283486847014) (lf 3539291) (lf 3539291))) (node (node (lf 48929945346069) (lf 954848888547098652) (lf 48929945346069) (lf 48929945346069)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062978719843958954) (lf 6051252709085342334988) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 2684551175)) (node (node (lf 1335331) (lf 125351036928040) (lf 1335331) (lf 1335331)) (node (lf 114912724066449) (lf 1103490769484300296) (lf 114912724066449) (lf 114912724066449)) (node (lf 134156258083004) (lf 7305658332095684329492) (lf 134156258083004) (lf 134156258083004)) (lf 116557561364532))) (node (node (node (lf 79174032212100) (lf 3489988632) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709976289488486540) (lf 123151745204276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832804045) (lf 134705745477726) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 6493992592248802672672) (lf 3424567) (lf 3424567))) (node (node (lf 11879456909) (lf 1117004865827602456) (lf 11879456909) (lf 11879456909)) (node (lf 55530505183301) (lf 954875276826345526) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1044931879700398088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539301) (lf 936849888971980842) (lf 3539301) (lf 3539301))) (node (node (lf 120407060603027) (lf 9150485866255372320796) (lf 120407060603027) (lf 120407060603027)) (node (lf 42336231399437) (lf 8412724213885960978504) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 747674509863337996) (lf 131407411994831) (lf 131407411994831)) (lf 119856096296984)) (node (node (lf 55528894275619) (lf 981901273039798312) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295916691) (lf 1103473178103300116) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 909808493555908628) (lf 3227913) (lf 3227913)) (lf 119856096297014))))) (node (node (node (node (node (lf 155653) (lf 128651921014838) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1117009263874179112) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698569875) (lf 134705744871444) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7674755343157132083220) (lf 3195149) (lf 3195149))) (node (node (lf 106507) (lf 116553870016536) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 109955995090996) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034767) (lf 6051162634893771505672) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 828753601639006240) (lf 3440955) (lf 3440955))) (node (node (lf 11879587985) (lf 1117009263874179096) (lf 11879587985) (lf 11879587985)) (node (lf 97926681079912863791333380) (lf 981901273039798326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780423) (lf 909801896486141960) (lf 65428391780423) (lf 65428391780423)) (node (lf 3359083) (lf 936845484885573680) (lf 3359083) (lf 3359083))) (node (node (lf 119857170497674) (lf 8265096193911231774748) (lf 119857170497674) (lf 119857170497674)) (node (lf 1495239061920055308) (lf 8634103157169387765832) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 24696963152) (lf 101164465553420) (lf 24696963152) (lf 24696963152)) (lf 126452897726488))) (node (node (node (lf 1204359) (lf 1026930672914726919) (lf 1204359) (lf 1204359)) (node (lf 126455045701766) (lf 954857684640104492) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966907031) (lf 134705745002532) (lf 14966907031) (lf 14966907031)) (node (lf 3277079) (lf 1044926383081701398) (lf 3277079) (lf 3277079))) (node (node (lf 81000834017446539126980612) (lf 1116987273641295896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840787) (lf 954875276826345524) (lf 3959840787) (lf 3959840787)) (node (lf 1843297) (lf 7674512142180183867400) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 891800693055733792) (lf 3408201) (lf 3408201))) (node (node (lf 14161240211) (lf 918820090991149084) (lf 14161240211) (lf 14161240211)) (node (lf 44535120453701) (lf 1053968763756265526) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999206) (lf 6272559594774731063308) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473779) (lf 127556636950596) (lf 3473779) (lf 3473779))) (node (node (lf 121506840682637) (lf 1026915279751708712) (lf 121506840682637) (lf 121506840682637)) (node (lf 7449747535) (lf 9150566961834990714964) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 828747003763834900) (lf 1859763) (lf 1859763)) (lf 9060139048))) (node (node (node (lf 2483134469) (lf 1008926172627337306) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 7822320301741961707564) (lf 58827831861283) (lf 58827831861283)) (node (lf 12691792317210304249880) (lf 134702523875376) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211559) (lf 720660607338283034) (lf 3211559) (lf 3211559))) (node (node (lf 253969) (lf 119852807667736) (lf 253969) (lf 253969)) (node (lf 1414162721943142426) (lf 1053962166686400564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709957996704) (lf 6125039683181291503624) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473749) (lf 90165859614756) (lf 3473749) (lf 3473749))) (node (node (lf 116558702747794) (lf 900805692213329948) (lf 116558702747794) (lf 116558702747794)) (node (lf 114362699792520) (lf 1117009263874179130) (lf 114362699792520) (lf 114362699792520)) (node (lf 1630363545429098570) (lf 7453160222693544607756) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473789)) (node (node (lf 53328528777241) (lf 112155286749224) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040845519) (lf 9150621011627589025888) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583256) (lf 6125057704176870785044) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94567328563244))) (node (node (node (lf 1122439) (lf 85764591550488) (lf 1122439) (lf 1122439)) (node (lf 1351104630041640972) (lf 9150566939844758159404) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 999920078253867162) (lf 16443572292) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211569) (lf 747682206444732442) (lf 3211569) (lf 3211569))) (node (node (lf 2214731789) (lf 954873077803057176) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 123151745237046) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 747672309497905160) (lf 15772442787) (lf 15772442787)) (node (lf 3318163) (lf 91265371242534) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233365) (lf 1053928081825644572) (lf 48930482233365) (lf 48930482233365)) (node (lf 129207314784459) (lf 8043735289215570313288) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 7305631306099873546252) (lf 15906676941) (lf 15906676941)) (lf 9060122648)) (node (node (lf 11476967587) (lf 1008916274136809512) (lf 11476967587) (lf 11476967587)) (node (lf 941365585509941392) (lf 666609718516678668) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 6494019607249497178132) (lf 3195139) (lf 3195139)) (lf 125353654517812)))) (node (node (node (node (lf 155659) (lf 119856096297018) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 1053962166686400552) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734814781461) (lf 134705744920602) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162383) (lf 828747003898052630) (lf 3162383) (lf 3162383))) (node (node (lf 1155211) (lf 126450682626072) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 125351036928052) (lf 1450033) (lf 1450033)) (node (lf 1576312652513787934) (lf 630578719186059272) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3350935) (lf 747685504979615776) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 1026943867054456856) (lf 1204243) (lf 1204243)) (node (lf 98531217785703672605851654) (lf 1053958868151468086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400242012120989734) (lf 891787498916200456) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539307) (lf 114361557975108) (lf 3539307) (lf 3539307))) (node (node (lf 15944730714125) (lf 9150566931048665137180) (lf 15944730714125) (lf 15944730714125)) (node (lf 121510062301325) (lf 9150639012831959007304) (lf 121510062301325) (lf 121510062301325)) (node (lf 958563) (lf 127555697999884) (lf 958563) (lf 958563)) (lf 774704907143184412))) (node (node (node (lf 1335435) (lf 1117002667811340360) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 1035922479140732972) (lf 22542605918217) (lf 22542605918217)) (node (lf 14899789974) (lf 101166210785318) (lf 14899789974) (lf 14899789974)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))) (node (node (lf 112710479126669) (lf 112155286732824) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716796102272647188) (lf 1035940071326974004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287299617) (lf 6124994647185017716744) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 828755800930730020) (lf 3342667) (lf 3342667))) (node (node (lf 46732801122323) (lf 1026906483658653724) (lf 46732801122323) (lf 46732801122323)) (node (lf 44535120453641) (lf 954873077803057210) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835916005) (lf 7305577262904345001996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408249) (lf 127557308121156) (lf 3408249) (lf 3408249))) (node (node (lf 8117414157133615939732) (lf 3892740136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7674539170375017906196) (lf 958565) (lf 958565)) (lf 116557292929064))) (node (node (node (lf 4630814725) (lf 1026943869671735392) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 8486403088396713525292) (lf 129204227498147) (lf 129204227498147)) (node (lf 1794139) (lf 134701986283568) (lf 1794139) (lf 1794139)) (node (lf 3326247) (lf 720660608680460314) (lf 3326247) (lf 3326247))) (node (node (lf 385055) (lf 128649974431768) (lf 385055) (lf 385055)) (node (lf 1548473) (lf 1053965465221333044) (lf 1548473) (lf 1548473)) (node (lf 7181475939) (lf 7453205256490795139080) (lf 7181475939) (lf 7181475939)) (node (lf 3211609) (lf 792724799788285990) (lf 3211609) (lf 3211609))) (node (node (lf 1237015) (lf 1008892084880834588) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 1035951066443415610) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 6272586616372495335436) (lf 131407546245323) (lf 131407546245323)) (lf 85771235328007)) (node (node (lf 10625756950164884619280) (lf 125351036895272) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6510223437) (lf 1103458883646619656) (lf 6510223437) (lf 6510223437)) (node (lf 3113076) (lf 7305649324896429572116) (lf 3113076) (lf 3113076)) (lf 1008900883859898412))) (node (node (node (lf 1122313) (lf 85765799510040) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305051) (lf 134705745281094) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 936849887898239002) (lf 3391797) (lf 3391797))) (node (node (lf 3288473609) (lf 1035937872303685656) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 954873077803057206) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105700) (lf 8191102041038283653128) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3490145) (lf 909818390100131878) (lf 3490145) (lf 3490145))) (node (node (lf 32437673631771) (lf 981870486714007580) (lf 32437673631771) (lf 32437673631771)) (node (lf 8634004080183119200394) (lf 8634031099575349706824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999)) (lf 9060171800)) (node (node (lf 12013854883) (lf 954875276826345512) (lf 12013854883) (lf 12013854883)) (node (lf 1728595) (lf 1103473177566429196) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7674638249566820237332) (lf 3318163) (lf 3318163)) (lf 136348770959412)))) (node (node (node (node (lf 548883) (lf 136348770959418) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 1117015860944044072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12544308434414017740820) (lf 1103473179177041956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293455) (lf 720658409657204758) (lf 3293455) (lf 3293455))) (node (node (lf 1155085) (lf 94561624227864) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 918844280247222324) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101321435) (lf 5682263782215928414216) (lf 15101321435) (lf 15101321435)) (node (lf 3227973) (lf 7674638256163890004000) (lf 3227973) (lf 3227973))) (node (node (lf 10134659219) (lf 1053967664244621336) (lf 10134659219) (lf 10134659219)) (node (lf 127007083520195) (lf 1035947767908483126) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 1044949471886704648) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408241) (lf 127556906319946) (lf 3408241) (lf 3408241))) (node (node (lf 1279038238836817932) (lf 9150638988642703196188) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1062963875027697804) (lf 8486457149184428113996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 5903633724897170210836) (lf 974899) (lf 974899)) (lf 900805696441352220))) (node (node (node (lf 1597603) (lf 1117004867103031372) (lf 1597603) (lf 1597603)) (node (lf 10920688686960707141640) (lf 900814488306368556) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 53332287332377) (lf 1103496269055787046) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178785) (lf 909809593067536406) (lf 3178785) (lf 3178785))) (node (node (lf 112711552966797) (lf 125351036878872) (lf 112711552966797) (lf 112711552966797)) (node (lf 1396180759362289686) (lf 1008922871206674484) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1585320401054597152) (lf 675614716802023432) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178833) (lf 792723698934480932) (lf 3178833) (lf 3178833))) (node (node (lf 46731190509573) (lf 774704901438930972) (lf 46731190509573) (lf 46731190509573)) (node (lf 48933166948361) (lf 1035937872303685690) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117020816129425608) (lf 8191020978444014092300) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506553) (lf 130857453862980) (lf 3506553) (lf 3506553))) (node (node (lf 2214846491) (lf 119852807651368) (lf 2214846491) (lf 2214846491)) (node (lf 14027448519) (lf 9150639019429028773972) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 6493974571253223391252) (lf 2007269) (lf 2007269)) (lf 123154362794024))) (node (node (node (lf 10000375941) (lf 1117015861950873696) (lf 10000375941) (lf 10000375941)) (node (lf 128654337392778) (lf 8265060173910305767468) (lf 128654337392778) (lf 128654337392778)) (node (lf 1558297154224209946) (lf 134703463465030) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162411) (lf 738675005847797786) (lf 3162411) (lf 3162411))) (node (node (lf 1187979) (lf 116553870163992) (lf 1187979) (lf 1187979)) (node (lf 1515681) (lf 1117018059967332404) (lf 1515681) (lf 1515681)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987))) (node (node (lf 10134634630) (lf 1116978477548339228) (lf 10134634630) (lf 10134634630)) (node (lf 58829979623499) (lf 1117021358502264890) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 7453178237092054122508) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 136348770959367)) (node (node (lf 15100813469) (lf 112155286781992) (lf 15100813469) (lf 15100813469)) (node (lf 123709085573325) (lf 1103478674856214536) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941725) (lf 6494001592850987663380) (lf 1941725) (lf 1941725)) (lf 9328607284))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047514136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 112155286749236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101305045) (lf 134705745363024) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 127553684144154) (lf 3522869) (lf 3522869))) (node (node (lf 5436219409) (lf 1008918473160097816) (lf 5436219409) (lf 5436219409)) (node (lf 15235375299) (lf 1035937872303685686) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 792708305771692040) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424613) (lf 792726998811541546) (lf 3424613) (lf 3424613))) (node (node (lf 50031738740763) (lf 8265042150715703230492) (lf 50031738740763) (lf 50031738740763)) (node (lf 1679437) (lf 8486484168583169130568) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 738667310608580620) (lf 7449927727) (lf 7449927727)) (lf 116557292929048)) (node (node (lf 1351717) (lf 1035940071326973992) (lf 1351717) (lf 1351717)) (node (lf 1745107) (lf 134705744805900) (lf 1745107) (lf 1745107)) (node (lf 3547567) (lf 101165002588180) (lf 3547567) (lf 3547567)) (lf 116557292929078)))) (node (node (node (node (lf 1138821) (lf 954873081225707592) (lf 1138821) (lf 1138821)) (node (lf 56628540137507) (lf 1117021358502264872) (lf 56628540137507) (lf 56628540137507)) (node (lf 1098999269653364884) (lf 134701180813348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227925) (lf 828753600967917590) (lf 3227925) (lf 3227925))) (node (node (lf 42334217674757) (lf 954857684640038936) (lf 42334217674757) (lf 42334217674757)) (node (lf 3691421747) (lf 1026930672914726964) (lf 3691421747) (lf 3691421747)) (node (lf 14967070927) (lf 6493920521460625080328) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 127555698163744) (lf 3227975) (lf 3227975))) (node (node (lf 10403111059) (lf 774704900767809564) (lf 10403111059) (lf 10403111059)) (node (lf 15503777987) (lf 1035951066443415606) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 5682263784414951669772) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506545) (lf 127558248497246) (lf 3506545) (lf 3506545))) (node (node (lf 86322065875085) (lf 918828887084204072) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695823) (lf 8486511192379956658252) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 828744804740546580) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116978478823964700))) (node (node (node (lf 1409359877) (lf 1035944471588290644) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 1026915279751790636) (lf 32438747504683) (lf 32438747504683)) (node (lf 66526963769417) (lf 1103478677137915946) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326241) (lf 936831191771381782) (lf 3326241) (lf 3326241))) (node (node (lf 7527046286980976582794) (lf 3892756504) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 32439015923739) (lf 1117009263874179124) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890896033) (lf 6493947543058389352456) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342673) (lf 909828290805055524) (lf 3342673) (lf 3342673))) (node (node (lf 83418980732527781374738436) (lf 8412490002516081475612) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 114912455614601) (lf 1008918473160097850) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093896) (lf 6051207673089068548108) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375485) (lf 1044949476315889738) (lf 3375485) (lf 3375485))) (node (node (lf 6375596059) (lf 128649974415400) (lf 6375596059) (lf 6375596059)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 7453205263087864905748) (lf 7986798647) (lf 7986798647)) (lf 128652189450280))) (node (node (node (lf 73735) (lf 1117018061242564708) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 8412670155297269645356) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066955) (lf 134706147819630) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 1044925283838492698) (lf 3440941) (lf 3440941))) (node (node (lf 1695879) (lf 126450682773528) (lf 1695879) (lf 1695879)) (node (lf 12685025441) (lf 109955995090998) (lf 12685025441) (lf 12685025441)) (node (lf 15772475619) (lf 738665111585325064) (lf 15772475619) (lf 15772475619)) (node (lf 3162463) (lf 127555698212902) (lf 3162463) (lf 3162463))) (node (node (lf 18143619768329) (lf 981870486713974812) (lf 18143619768329) (lf 18143619768329)) (node (lf 99740291233317385855918090) (lf 8412634141893413404744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 6125039685380314759180) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060024344)) (node (node (lf 2617548835) (lf 136347495383080) (lf 2617548835) (lf 2617548835)) (node (lf 123709085556881) (lf 1103496267042521096) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958111) (lf 7453232284685629177876) (lf 1958111) (lf 1958111)) (lf 119856096297012))) (node (node (node (lf 900799099506311300) (lf 3624206360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709974640019669132) (lf 125351036895284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832803997) (lf 134706148212846) (lf 14832803997) (lf 14832803997)) (node (lf 3473719) (lf 738678304382681120) (lf 3473719) (lf 3473719))) (node (node (lf 14026940557) (lf 981901273039798296) (lf 14026940557) (lf 14026940557)) (node (lf 55531042054213) (lf 981896874993221686) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 936849886690279432) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359079) (lf 127555698245674) (lf 3359079) (lf 3359079))) (node (node (lf 85772310036618) (lf 8412634117704157593628) (lf 85772310036618) (lf 85772310036618)) (node (lf 44535388872717) (lf 8486511190180933402696) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 765688908372852748) (lf 16040943823) (lf 16040943823)) (lf 123151744958471)) (node (node (lf 29140078370853) (lf 1008922871206674472) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794259) (lf 1103478675661520916) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 936830091722784788) (lf 3260681) (lf 3260681)) (lf 123154362794038))))) (node (node (node (node (node (lf 286725) (lf 128652189450294) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 1008926169741606952) (lf 55528894275589) (lf 55528894275589)) (node (lf 1744981) (lf 1103512760522489876) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 936830092259754004) (lf 3244301) (lf 3244301))) (node (node (lf 221195) (lf 119852807553048) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 112155286782004) (lf 3154468903) (lf 3154468903)) (node (lf 1576312652513886286) (lf 6124949611188743929864) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3473723) (lf 747685503637438496) (lf 3473723) (lf 3473723))) (node (node (lf 14027071633) (lf 1026940568519524376) (lf 14027071633) (lf 14027071633)) (node (lf 97926681115943860034904068) (lf 1008922871206674486) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 936823494653018120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 96762929381424) (lf 3391851) (lf 3391851))) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 1286173) (lf 1286173)) (node (lf 121510062301387) (lf 9150611991234194735176) (lf 121510062301387) (lf 121510062301387)) (node (lf 24696963120) (lf 909828289194442764) (lf 24696963120) (lf 24696963120)) (lf 136348502523928))) (node (node (node (lf 1335431) (lf 1026930672914726923) (lf 1335431) (lf 1335431)) (node (lf 15436406918) (lf 981879282806980652) (lf 15436406918) (lf 15436406918)) (node (lf 14899888326) (lf 1103512761596231716) (lf 14899888326) (lf 14899888326)) (node (lf 3326231) (lf 6494019608349008805910) (lf 3326231) (lf 3326231))) (node (node (lf 86321394720901) (lf 3624304664) (lf 86321394720901) (lf 86321394720901)) (node (lf 12013813906) (lf 981896874993221684) (lf 12013813906) (lf 12013813906)) (node (lf 53332690018385) (lf 666607517547266056) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 828753601907441700) (lf 3162443) (lf 3162443))) (node (node (lf 7748434236364146507923) (lf 954848888546983964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964805) (lf 1117019159478976566) (lf 48933166964805) (lf 48933166964805)) (node (lf 1044962122311188646) (lf 6493920523659648335884) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3506547) (lf 127556905418820) (lf 3506547) (lf 3506547))) (node (node (lf 121506572181645) (lf 1035922479140667432) (lf 121506572181645) (lf 121506572181645)) (node (lf 5302214727) (lf 8412724220483030745172) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 693635711039127572) (lf 1728691) (lf 1728691)) (lf 109960223064104))) (node (node (node (lf 4630618117) (lf 1053962168901124186) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 8043681230626878980140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12691900403601361141784) (lf 134701986119728) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227943) (lf 7305631313796454940698) (lf 3227943) (lf 3227943))) (node (node (lf 385041) (lf 123151745204248) (lf 385041) (lf 385041)) (node (lf 1548461) (lf 1117012562409111604) (lf 1548461) (lf 1548461)) (node (lf 123709823778976) (lf 6493974564656153624584) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490133) (lf 936838888352776228) (lf 3490133) (lf 3490133))) (node (node (lf 116558232961156) (lf 918820090991247388) (lf 116558232961156) (lf 116558232961156)) (node (lf 1044949476249747592) (lf 1026940568519524410) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1630363545429098538) (lf 7674521151578461880332) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506557)) (node (node (lf 10625473221738958618640) (lf 116553870131240) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1712209) (lf 9150639026026098540640) (lf 1712209) (lf 1712209)) (node (lf 206716307144792) (lf 6272631656766815633428) (lf 206716307144792) (lf 206716307144792)) (lf 900814492534374444))) (node (node (node (lf 1237127) (lf 774704900767711256) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 8412724198492798189612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 999920078253801626) (lf 134706147213380) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244337) (lf 1044926383350136858) (lf 3244337) (lf 3244337))) (node (node (lf 3288473613) (lf 981894675969933336) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 125351036928054) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 7305658325498614562824) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342687) (lf 7674737338654227218470) (lf 3342687) (lf 3342687))) (node (node (lf 48929945329673) (lf 1116978477548355612) (lf 48929945329673) (lf 48929945329673)) (node (lf 120410416439491) (lf 8265096218100487585864) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 7453205258689818394636) (lf 15906676909) (lf 15906676909)) (lf 9328558104)) (node (node (lf 12013838499) (lf 1026930672914726952) (lf 12013838499) (lf 12013838499)) (node (lf 1008921229322190992) (lf 1103463281961631756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 7453250299084138692628) (lf 3227907) (lf 3227907)) (lf 126453166161972)))) (node (node (node (node (lf 286731) (lf 123154362794042) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 1117012562409111592) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933972254741) (lf 1103472079396962336) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 1269899) (lf 128649974317080) (lf 1269899) (lf 1269899)) (node (lf 26941189365801) (lf 126450682773556) (lf 26941189365801) (lf 26941189365801)) (node (lf 1576312102422429726) (lf 7453115184498247565320) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3547567) (lf 8191102054232423186464) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 1035951066443415576) (lf 1543675923) (lf 1543675923)) (node (lf 12027736542807803314182) (lf 1117009263874179126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777123) (lf 1044943974328483848) (lf 131407277777123) (lf 131407277777123)) (node (lf 3285391) (lf 15570763844) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 9150593952646429409308) (lf 18143888187405) (lf 18143888187405)) (node (lf 130306155323533) (lf 8043735291414593568844) (lf 130306155323533) (lf 130306155323533)) (node (lf 958547) (lf 1071957875780075532) (lf 958547) (lf 958547)) (lf 85771235524636))) (node (node (node (lf 1597579) (lf 1117002668079775816) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 1053936877918650412) (lf 26940786663433) (lf 26940786663433)) (node (lf 122059885166742) (lf 134702523793446) (lf 122059885166742) (lf 122059885166742)) (node (lf 3440925) (lf 792716003695263766) (lf 3440925) (lf 3440925))) (node (node (lf 112711552868493) (lf 116553870114840) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387172460461588500) (lf 1053954470104891444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457315920) (lf 6493929528659879837704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391821) (lf 765702102512386084) (lf 3391821) (lf 3391821))) (node (node (lf 29139004497941) (lf 1035913683047612444) (lf 29139004497941) (lf 29139004497941)) (node (lf 48933166964745) (lf 981894675969933370) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 7453151215494289850380) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424633) (lf 122052099637316) (lf 3424633) (lf 3424633))) (node (node (lf 8117414157133615939724) (lf 109955995041832) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 693635712381304852) (lf 958549) (lf 958549)) (lf 116553870016523))) (node (node (node (lf 9463472261) (lf 1035951068658057312) (lf 9463472261) (lf 9463472261)) (node (lf 94569476931722) (lf 8633977040986658373676) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232909840411) (lf 134705745100848) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408169) (lf 6125057707475405668378) (lf 3408169) (lf 3408169))) (node (node (lf 647199) (lf 136347495350296) (lf 647199) (lf 647199)) (node (lf 1548465) (lf 1117015860944044084) (lf 1548465) (lf 1548465)) (node (lf 6778806339) (lf 7674566185375712411656) (lf 6778806339) (lf 6778806339)) (node (lf 3227993) (lf 1044931881713664038) (lf 3227993) (lf 3227993))) (node (node (lf 30238650343447) (lf 1026906483658752028) (lf 30238650343447) (lf 30238650343447)) (node (lf 50033081294923) (lf 1053965465221333050) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407411962059) (lf 828747003226963980) (lf 131407411962059) (lf 131407411962059)) (lf 9060024331)) (node (node (lf 10625756950164750401552) (lf 126450682740776) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6510223433) (lf 1103469878763061256) (lf 6510223433) (lf 6510223433)) (node (lf 2007277) (lf 7453223277486374420500) (lf 2007277) (lf 2007277)) (lf 1116987274916986924))) (node (node (node (lf 40134926082057) (lf 900805692213133336) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739125901) (lf 9150638997438796218412) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832853205) (lf 1103512763877933126) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 101165405241370) (lf 3424565) (lf 3424565))) (node (node (lf 5435957257) (lf 1053952271081603096) (lf 5435957257) (lf 5435957257)) (node (lf 14161600707) (lf 981894675969933366) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 1044926382142177288) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3514795) (lf 936839987864404006) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 1116978477548388380) (lf 32437539397651) (lf 32437539397651)) (node (lf 8634058124478226456714) (lf 9150539933640156676168) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449960551) (lf 738667309266403340) (lf 7449960551) (lf 7449960551)) (lf 9328607256)) (node (node (lf 15235080355) (lf 981896874993221672) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 1103478675124649996) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 792714904183635988) (lf 3416479) (lf 3416479)) (lf 9328607286)))) (node (node (node (node (lf 548899) (lf 918844280247222279) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 1035953265466703912) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308436063486509076) (lf 1103475378200330276) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326223) (lf 6272631657866327261206) (lf 3326223) (lf 3326223))) (node (node (lf 24740957921293) (lf 94561892663320) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 954873077803057204) (lf 11879686289) (lf 11879686289)) (node (lf 15101321423) (lf 5903624711100845686792) (lf 15101321423) (lf 15101321423)) (node (lf 3342661) (lf 792721501253402656) (lf 3342661) (lf 3342661))) (node (node (lf 10403094675) (lf 1117018059967332376) (lf 10403094675) (lf 10403094675)) (node (lf 13893181639) (lf 1053962166686400566) (lf 13893181639) (lf 13893181639)) (node (lf 131407277777063) (lf 8781587002582412951560) (lf 131407277777063) (lf 131407277777063)) (node (lf 3441009) (lf 114361558040656) (lf 3441009) (lf 3441009))) (node (node (lf 1279039888305586188) (lf 94561490010152) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811091) (lf 6051207677487115059220) (lf 811091) (lf 811091)) (lf 954848892238331932))) (node (node (node (lf 7158066364012550996100) (lf 981901276328181844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333088032240467976) (lf 954857684640120876) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 66526426865737) (lf 134701315194918) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 936831191234412566) (lf 3211553) (lf 3211553))) (node (node (lf 6346382602072256233604) (lf 126450682724376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 1026937269984591924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025212113) (lf 5903651732698609958920) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211601) (lf 7674638258362913259556) (lf 3211601) (lf 3211601))) (node (node (lf 46732801187861) (lf 774704901707366428) (lf 46732801187861) (lf 46732801187861)) (node (lf 48933703852041) (lf 1053952271081603130) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093924) (lf 1044916486805815308) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539321) (lf 936857580050448454) (lf 3539321) (lf 3539321))) (node (node (lf 2214846487) (lf 123151745187880) (lf 2214846487) (lf 2214846487)) (node (lf 14966989007) (lf 8412724223781565628506) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 828750302298767380) (lf 2007253) (lf 2007253)) (lf 125353386082344))) (node (node (node (lf 11074117765) (lf 1117015862219309152) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 1558295504352788506) (lf 134704134553680) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195179) (lf 7453223280784909303834) (lf 3195179) (lf 3195179))) (node (node (lf 1187975) (lf 119852807700504) (lf 1187975) (lf 1187975)) (node (lf 1450145) (lf 1053968763756265524) (lf 1450145) (lf 1450145)) (node (lf 15772459235) (lf 828752500516749320) (lf 15772459235) (lf 15772459235)) (node (lf 3473755) (lf 936849888703545382) (lf 3473755) (lf 3473755))) (node (node (lf 18143619768341) (lf 900805692213346332) (lf 18143619768341) (lf 18143619768341)) (node (lf 58829979607107) (lf 7822338331533634011208) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071986469458690218) (lf 7674539165976971395084) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85770966892568)) (node (node (lf 15100813457) (lf 116553870164008) (lf 15100813457) (lf 15100813457)) (node (lf 123709085573321) (lf 134702523547656) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941693) (lf 828753600833699860) (lf 1941693) (lf 1941693)) (lf 109960223064116))) (node (node (node (lf 79791760605869319544422404) (lf 1116978477548142616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486564) (lf 116553870131252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101305037) (lf 16443572312) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 7674737332057157451802) (lf 3359031) (lf 3359031))) (node (node (lf 9731940489) (lf 1026932871938015256) (lf 9731940489) (lf 9731940489)) (node (lf 55530505150531) (lf 1053952271081603126) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307766132901) (lf 7674638242969750470664) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457381) (lf 1044931881982099498) (lf 3457381) (lf 3457381))) (node (node (lf 50031738707987) (lf 8412616103305648078876) (lf 50031738707987) (lf 50031738707987)) (node (lf 44535388921925) (lf 8634058121173113978952) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503516619794991923246) (lf 1044925282898968588) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116557561364504)) (node (node (lf 29139809902627) (lf 1053954470104891432) (lf 29139809902627) (lf 29139809902627)) (node (lf 14698586323) (lf 1103512759985618956) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 999900282278887444) (lf 3178761) (lf 3178761)) (lf 116557561364534)))) (node (node (node (node (lf 1204357) (lf 954873077803057163) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 94561624293420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 134155184283796) (lf 1103490771363348516) (lf 134155184283796) (lf 134155184283796)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391))) (node (node (lf 42334217805837) (lf 1008900880973791256) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1035937872303685684) (lf 3959857203) (lf 3959857203)) (node (lf 1827035) (lf 828743704423596040) (lf 1827035) (lf 1827035)) (node (lf 3260743) (lf 936836688792551456) (lf 3260743) (lf 3260743))) (node (node (lf 12013723795) (lf 85765396955164) (lf 12013723795) (lf 12013723795)) (node (lf 15503843527) (lf 1053965465221333046) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 5903624713299868942348) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359091) (lf 130857454469230) (lf 3359091) (lf 3359091))) (node (node (lf 121506572230805) (lf 954857684640038952) (lf 121506572230805) (lf 121506572230805)) (node (lf 5436465227) (lf 9150593979034708475980) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 675621313871790100) (lf 2007267) (lf 2007267)) (lf 94567060045864))) (node (node (node (lf 2483101701) (lf 1053958870366240852) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 1116987273641377836) (lf 32438613270563) (lf 32438613270563)) (node (lf 53332287234073) (lf 134701583466538) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227941) (lf 6051252716781923729434) (lf 3227941) (lf 3227941))) (node (node (lf 7527046286980775231620) (lf 109955995058200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 172627285393450) (lf 1008926169741606964) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709958095056) (lf 693629113969360904) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375445) (lf 127555698196516) (lf 3375445) (lf 3375445))) (node (node (lf 117108525670547) (lf 9150359765465805717532) (lf 117108525670547) (lf 117108525670547)) (node (lf 128106595147913) (lf 1117004865827602490) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355080077512) (lf 6272568601973985820684) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391869) (lf 127557308186704) (lf 3391869) (lf 3391869))) (node (node (lf 6375596055) (lf 136347495333928) (lf 6375596055) (lf 6375596055)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 7674566191972782178324) (lf 2039929) (lf 2039929)) (lf 136348502523944))) (node (node (node (lf 188423) (lf 1053968765970890854) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8486457131592242069548) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245066907) (lf 134703462531140) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 828753601236353050) (lf 3457325) (lf 3457325))) (node (node (lf 113259362467974) (lf 128649974464536) (lf 113259362467974) (lf 113259362467974)) (node (lf 12416589985) (lf 112155286782006) (lf 12416589985) (lf 12416589985)) (node (lf 15504007363) (lf 1044925282630533128) (lf 15504007363) (lf 15504007363)) (node (lf 3211615) (lf 1071957877524906022) (lf 3211615) (lf 3211615))) (node (node (lf 48930482233367) (lf 1008892084880850972) (lf 48930482233367) (lf 48930482233367)) (node (lf 99740291233317385788735498) (lf 8486421118188385828936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 6493974566855176880140) (lf 15906726117) (lf 15906726117)) (lf 2684551179)) (node (node (lf 2885984291) (lf 918844280247222312) (lf 2885984291) (lf 2885984291)) (node (lf 123709085524113) (lf 134699301928968) (lf 123709085524113) (lf 123709085524113)) (node (lf 1949918) (lf 7674593213570546450452) (lf 1949918) (lf 1949918)) (lf 123154362794036))) (node (node (node (lf 109960357789828) (lf 3892641816) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 126450682740788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832738461) (lf 5460866824533992112136) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 7674584212968361459744) (lf 3522871) (lf 3522871))) (node (node (lf 10805715081) (lf 1008922871206674456) (lf 10805715081) (lf 10805715081)) (node (lf 55531042086981) (lf 1008918473160097846) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 101164197281800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408231) (lf 127554757885994) (lf 3408231) (lf 3408231))) (node (node (lf 981870491076804746) (lf 8486421093999130017820) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1495239061920104516) (lf 8634085142770878251080) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16040911055) (lf 1044928581433901068) (lf 16040911055) (lf 16040911055)) (lf 123154362794008)) (node (node (lf 55528357437477) (lf 1026937269984591912) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 134702523645972) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 81369766592532) (lf 3293449) (lf 3293449)) (lf 123154631229494))))) (node (node (node (node (node (lf 548869) (lf 136348770959414) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1026940568519524392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933972369477) (lf 765696606900404250) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260685) (lf 8191291198819703324692) (lf 3260685) (lf 3260685))) (node (node (lf 352267) (lf 123151745089560) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 116553870164020) (lf 7449468971) (lf 7449468971)) (node (lf 12913153249393756454942) (lf 6272523563778688778248) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506491) (lf 7453232291282698944544) (lf 3506491) (lf 3506491))) (node (node (lf 14027202705) (lf 1035947767908483096) (lf 14027202705) (lf 14027202705)) (node (lf 1630279) (lf 1026937269984591926) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 74772696825864) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 936845485422542896) (lf 3441003) (lf 3441003))) (node (node (lf 18143888236565) (lf 8486457122796149047324) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912724082829) (lf 8634112164368642523208) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522141232) (lf 936849886958714892) (lf 202317522141232) (lf 202317522141232)) (lf 136348770959384))) (node (node (node (lf 1597575) (lf 1026930675532202056) (lf 1597575) (lf 1597575)) (node (lf 126455045701766) (lf 1008900880973856812) (lf 126455045701766) (lf 126455045701766)) (node (lf 14899888278) (lf 1103475378334548006) (lf 14899888278) (lf 14899888278)) (node (lf 3162395) (lf 792716002353086486) (lf 3162395) (lf 3162395))) (node (node (lf 95117487743109) (lf 3892740120) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387172460461703204) (lf 1008918473160097844) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690018337) (lf 5903633718300100444168) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 747687704002871332) (lf 3195211) (lf 3195211))) (node (node (lf 1220629) (lf 981870486713860124) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 1117021358502264886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071984270166769830) (lf 828743704692031500) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3252619) (lf 114355115524164) (lf 3252619) (lf 3252619))) (node (node (lf 6936696433977169445004) (lf 1116987273641295912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6375989323) (lf 8486511196778003169364) (lf 6375989323) (lf 6375989323)) (node (lf 134155586912434) (lf 7305604288900155785236) (lf 134155586912434) (lf 134155586912434)) (lf 109960491499560))) (node (node (node (lf 2483200005) (lf 1117012563684425818) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8265042159511796252716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691900407449987383320) (lf 1103490772168654896) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260711) (lf 7453205266386399789082) (lf 3260711) (lf 3260711))) (node (node (lf 647185) (lf 125351036895256) (lf 647185) (lf 647185)) (node (lf 1548445) (lf 1026943867054456884) (lf 1548445) (lf 1548445)) (node (lf 1859683) (lf 828750301493461000) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 828755801064947750) (lf 3539285) (lf 3539285))) (node (node (lf 954848892909928580) (lf 954848888547082268) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127556839325832) (lf 1117012562409111610) (lf 127556839325832) (lf 127556839325832)) (node (lf 1630363545428901930) (lf 6051225687487578062860) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539325)) (node (node (lf 87046200935750735069642768) (lf 119852807667752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 53331750395977) (lf 9150621013826612281444) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712106216) (lf 6493992585651732906004) (lf 16712106216) (lf 16712106216)) (lf 954857688331354156))) (node (node (node (lf 1368199) (lf 85765396856856) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 990912328639266970) (lf 1103496271203270726) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309873) (lf 828755800259641370) (lf 3309873) (lf 3309873))) (node (node (lf 5435957261) (lf 1008916274136809496) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 136347495383094) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 891803991590617126) (lf 3408225) (lf 3408225))) (node (node (lf 48930482233353) (lf 900805692213379100) (lf 48930482233353) (lf 48930482233353)) (node (lf 129207314800843) (lf 8412670170690432434248) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301)) (lf 9060139032)) (node (node (lf 15235063971) (lf 1053952271081603112) (lf 15235063971) (lf 15235063971)) (node (lf 1008921229322158224) (lf 1103472078054785036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3252619) (lf 792714902841458708) (lf 3252619) (lf 3252619)) (lf 128651921014836)))) (node (node (node (node (lf 548875) (lf 123154631229498) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 1026943867054456872) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308436063486623812) (lf 1103478676466827296) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244303) (lf 828750302432985110) (lf 3244303) (lf 3244303))) (node (node (lf 1400971) (lf 136347495235608) (lf 1400971) (lf 1400971)) (node (lf 3288703017) (lf 128649974464564) (lf 3288703017) (lf 3288703017)) (node (lf 15101321435) (lf 7674476113383164837896) (lf 15101321435) (lf 15101321435)) (node (lf 3178821) (lf 792721499911225376) (lf 3178821) (lf 3178821))) (node (node (lf 1812111379) (lf 1117015860944044056) (lf 1812111379) (lf 1812111379)) (node (lf 12027736546106405347334) (lf 1008926169741606966) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108608643271) (lf 7674755336560062316552) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309935) (lf 127556637884486) (lf 3309935) (lf 3309935))) (node (node (lf 1279039888305635348) (lf 8486529180390187106332) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1062970472298815690) (lf 8265096220299510841420) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 974947) (lf 909804096448970764) (lf 974947) (lf 974947)) (lf 85771235541020))) (node (node (node (lf 1335443) (lf 1008918476045942860) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1116987273641361452) (lf 26940786647049) (lf 26940786647049)) (node (lf 53332287332425) (lf 134701315031078) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 101165136805910) (lf 3490077) (lf 3490077))) (node (node (lf 95118293049477) (lf 119852807651352) (lf 95118293049477) (lf 95118293049477)) (node (lf 1396146124410372118) (lf 1117004865827602484) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1585320401457315872) (lf 828744803935240200) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457357) (lf 1044928583044513828) (lf 3457357) (lf 3457357))) (node (node (lf 46731190542357) (lf 1116978477548240924) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933703852101) (lf 1008916274136809530) (lf 48933703852101) (lf 48933703852101)) (node (lf 136904835915977) (lf 7674512144379207122956) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 15569977412) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 112155286732840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7449862223) (lf 9150611997831264501844) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 6051252713483388846100) (lf 958517) (lf 958517)) (lf 116557561364520))) (node (node (node (lf 10000343173) (lf 1053965467167572064) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 9150485875051465343020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1558297154224275530) (lf 1103512762401538096) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457321) (lf 6493992588950267789338) (lf 3457321) (lf 3457321))) (node (node (lf 647215) (lf 109955995090968) (lf 647215) (lf 647215)) (node (lf 1548449) (lf 1035953265466703924) (lf 1548449) (lf 1548449)) (node (lf 7181492323) (lf 720650713075810312) (lf 7181492323) (lf 7181492323)) (node (lf 3277145) (lf 101166210383910) (lf 3277145) (lf 3277145))) (node (node (lf 84022336846697872777953286) (lf 1035913683047710748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 58829174317131) (lf 1117015860944044090) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411962027) (lf 693631312992616460) (lf 131407411962027) (lf 131407411962027)) (lf 9328574471)) (node (node (lf 10805813393) (lf 136347495350312) (lf 10805813393) (lf 10805813393)) (node (lf 101553310987325458780586000) (lf 1103472077786349576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007261) (lf 7674584206371291693076) (lf 2007261) (lf 2007261)) (lf 3624304647))) (node (node (node (lf 79790579942186610048679940) (lf 981870486713761816) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 3892756532) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853197) (lf 134705745313866) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 999900282681540634) (lf 3473717) (lf 3473717))) (node (node (lf 3288604689) (lf 1117002666804314136) (lf 3288604689) (lf 3288604689)) (node (lf 15235342531) (lf 1008916274136809526) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245796859940) (lf 6494019600652427411464) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3375461) (lf 7453277332776530870314) (lf 3375461) (lf 3375461))) (node (node (lf 50029725442067) (lf 7822320292945868685340) (lf 50029725442067) (lf 50029725442067)) (node (lf 8634058123378647646346) (lf 8265123239698251857992) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960527) (lf 7453223273088327909388) (lf 7449960527) (lf 7449960527)) (lf 109960223064088)) (node (node (lf 12013887651) (lf 1008918473160097832) (lf 12013887651) (lf 12013887651)) (node (lf 6107586627) (lf 1103490769752735756) (lf 6107586627) (lf 6107586627)) (node (lf 3482023) (lf 909828289731313684) (lf 3482023) (lf 3482023)) (lf 109960223064118)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918844284206678088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1117018059967332392) (lf 1368103) (lf 1368103)) (node (lf 134155184283858) (lf 1103478676735262756) (lf 134155184283858) (lf 134155184283858)) (node (lf 3178773) (lf 6493992586751244533782) (lf 3178773) (lf 3178773))) (node (node (lf 42334217707533) (lf 900814488306286616) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879678096) (lf 981894675969933364) (lf 11879678096) (lf 11879678096)) (node (lf 1843423) (lf 6051198663690790535176) (lf 1843423) (lf 1843423)) (node (lf 3162439) (lf 936849888300892192) (lf 3162439) (lf 3162439))) (node (node (lf 12013707411) (lf 1117019159478976536) (lf 12013707411) (lf 12013707411)) (node (lf 127007486189767) (lf 1117012562409111606) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608413863) (lf 127552476348424) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457393) (lf 127557308973136) (lf 3457393) (lf 3457393))) (node (node (lf 88521223397525) (lf 94561624227880) (lf 88521223397525) (lf 88521223397525)) (node (lf 1062970472097464460) (lf 9150566957436944203852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 811059) (lf 6124994653782087483412) (lf 811059) (lf 811059)) (lf 981870490002604060))) (node (node (node (lf 1089541) (lf 1008922873824018516) (lf 1089541) (lf 1089541)) (node (lf 1333091880732491784) (lf 981879282806997036) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933972287513) (lf 134705745018918) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244321) (lf 891795195497594902) (lf 3244321) (lf 3244321))) (node (node (lf 7526974222789667537028) (lf 128649974415384) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1396180759362191382) (lf 1035944469373550644) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123710025212065) (lf 6051225685288554807304) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244369) (lf 792723700276658212) (lf 3244369) (lf 3244369))) (node (node (lf 46732801122309) (lf 7822194192156302082076) (lf 46732801122309) (lf 46732801122309)) (node (lf 12101460473106039078920) (lf 1117002666804314170) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 128108541542600) (lf 8781316788803793485836) (lf 128108541542600) (lf 128108541542600)) (node (lf 3187075) (lf 1044949476047454278) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 125351036878888) (lf 6375612447) (lf 6375612447)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 720657308803399700) (lf 8121147495) (lf 8121147495)) (lf 125353654517800))) (node (node (node (lf 11074183301) (lf 1035953267949748324) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8043735273822407524396) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610379350171) (lf 16443179096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244331) (lf 7674584209669826576410) (lf 3244331) (lf 3244331))) (node (node (lf 1695889) (lf 123151745237016) (lf 1695889) (lf 1695889)) (node (lf 12685090993) (lf 1117019159478976564) (lf 12685090993) (lf 12685090993)) (node (lf 15369789635) (lf 738665110243147784) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 101166210547750) (lf 3490139) (lf 3490139))) (node (node (lf 13745439023113) (lf 918820090991263772) (lf 13745439023113) (lf 13745439023113)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458493610) (lf 693631314334793740) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85771235328024)) (node (node (lf 123156108116112) (lf 123151745237032) (lf 123156108116112) (lf 123156108116112)) (node (lf 123709085556937) (lf 134699301765128) (lf 123709085556937) (lf 123709085556937)) (node (lf 1810621) (lf 747678906567671828) (lf 1810621) (lf 1810621)) (lf 112159514787892))) (node (node (node (lf 79791760605869320014209030) (lf 94560953106456) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707655931444491223180) (lf 119852807667764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101304989) (lf 134706147213400) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 6125057710773940551712) (lf 3408183) (lf 3408183))) (node (node (lf 10805715085) (lf 1035940071326973976) (lf 10805715085) (lf 10805715085)) (node (lf 46734412161093) (lf 1117002666804314166) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611234) (lf 792708307113869320) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3506533) (lf 909828291207708714) (lf 3506533) (lf 3506533))) (node (node (lf 85232590831888008332066826) (lf 8486403079600620503068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 44535388921869) (lf 9150566955237920948296) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943847) (lf 828753600296828940) (lf 16040943847) (lf 16040943847)) (lf 119855827861528)) (node (node (lf 55528088969251) (lf 1117004865827602472) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295916739) (lf 1103472078591655956) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 891794094777991188) (lf 3211529) (lf 3211529)) (lf 119855827861558)))) (node (node (node (node (lf 1335429) (lf 954873081494143048) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 900814488306352172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14967005383) (lf 1103496268921569316) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 747680007421476886) (lf 3211543) (lf 3211543))) (node (node (lf 80999653353768227677749252) (lf 1026915279751708696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1053952271081603124) (lf 3959873587) (lf 3959873587)) (node (lf 14967070927) (lf 666607516205088776) (lf 14967070927) (lf 14967070927)) (node (lf 3293511) (lf 87966836359200) (lf 3293511) (lf 3293511))) (node (node (lf 14161207443) (lf 85765531172892) (lf 14161207443) (lf 14161207443)) (node (lf 8486430125394151096454) (lf 1117015860944044086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 936857579513495620) (lf 3391859) (lf 3391859))) (node (node (lf 88521223348365) (lf 981879282806915112) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436465223) (lf 8486529206778466173004) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 6051225691885624573972) (lf 2007251) (lf 2007251)) (lf 9060122664))) (node (node (node (lf 4630585349) (lf 1117009264881107028) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 900814488306401324) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769369) (lf 1103490771766001706) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309861) (lf 6125039693076896153626) (lf 3309861) (lf 3309861))) (node (node (lf 139275) (lf 112155286749208) (lf 139275) (lf 139275)) (node (lf 172627285393434) (lf 1026940568519524404) (lf 172627285393434) (lf 172627285393434)) (node (lf 123709958095008) (lf 7674539163777948139528) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391829) (lf 1071957877390688292) (lf 3391829) (lf 3391829))) (node (node (lf 85771907383428) (lf 85765531271196) (lf 85771907383428) (lf 85771907383428)) (node (lf 128107132035209) (lf 981901273039798330) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 6493929530858903093260) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 1318945) (lf 3892756520) (lf 1318945) (lf 1318945)) (node (lf 14966972615) (lf 9150639022727563657306) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583256) (lf 720657310145576980) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 136348770959400))) (node (node (node (lf 319495) (lf 1117019160754192486) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 9150539918246993887276) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122610245001371) (lf 134704133701700) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 747682205102555162) (lf 3522861) (lf 3522861))) (node (node (lf 1187857) (lf 136347495383064) (lf 1187857) (lf 1187857)) (node (lf 103366442483872) (lf 116553870164022) (lf 103366442483872) (lf 103366442483872)) (node (lf 15504007331) (lf 6494001586253917896712) (lf 15504007331) (lf 15504007331)) (node (lf 3244383) (lf 891803990382641190) (lf 3244383) (lf 3244383))) (node (node (lf 48929945346057) (lf 1026906483658768412) (lf 48929945346057) (lf 48929945346057)) (node (lf 120410416455883) (lf 8633995070778330677320) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726093) (lf 828750301761896460) (lf 15906726093) (lf 15906726093)) (lf 9328459800)) (node (node (lf 2886000675) (lf 954873077803057192) (lf 2886000675) (lf 2886000675)) (node (lf 1008921229322191048) (lf 134705744773128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162371) (lf 747678907909849108) (lf 3162371) (lf 3162371)) (lf 123154631229492))) (node (node (node (lf 109960827576454) (lf 109955994943512) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719403) (lf 128649974431796) (lf 3288719403) (lf 3288719403)) (node (lf 8265136760400524181660) (lf 5682227753418909384712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359035) (lf 738678305724858400) (lf 3359035) (lf 3359035))) (node (node (lf 11879456905) (lf 1026937269984591896) (lf 11879456905) (lf 11879456905)) (node (lf 46734412128261) (lf 1026932871938015286) (lf 46734412128261) (lf 46734412128261)) (node (lf 1099008067021611172) (lf 127555697967112) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3424615) (lf 127555698294832) (lf 3424615) (lf 3424615))) (node (node (lf 119857237680266) (lf 9150503880653881835548) (lf 119857237680266) (lf 119857237680266)) (node (lf 1495239061920104460) (lf 9150593976835685220424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407344877774) (lf 792710506137124876) (lf 131407344877774) (lf 131407344877774)) (lf 123154631229464)) (node (node (lf 55528894308389) (lf 1035944469373550632) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728659) (lf 1103490770289606676) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 7674737328758622568468) (lf 3326217) (lf 3326217)) (lf 125353654517814))))))
set_option maxRecDepth 524288 in
private def p28377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdaa1b7c09106dd088e0338222844b019c1124253811e094a126c08f0499093e047824e9ea7023c7a945c78b62171a18fc069063d01fe031807e816f022c05b40b5811602d205dc08b017513de2d984f689ff16cc27f44fb8b6613ea27ec5b309f910762da841c883316d420c44178b6a105a20dc5b5083501ee031807a82fb02340be417b811a05ea0c0c08d03013dbe0288f6e9ff704047fd422780ce089a82cc5630bb13f360328fcca0af059c0e3465d8cde06a638c865c834f06a42eb81a69b77159c13a46638cc606240c38d2c8cc735940c58dba82a701940a946558cc619527e6c04d1f9941562b3838ea0a7013407a8f76a00f008c018831e8d571a2c3554f9f80a23e7a313c7370c4d3f9e04180e504ba010c04f460b81de022480384ab1fce182a0a7c10d02aa053a828c1ff1ea124d60c58934a09f07841084611863210a2068c0d10c221c343708486a09b018c028807aa0970efc29450498c220342803c39d200d3de60288f78a08f0cf403d5045820e0ecc06e5043820e0ed406e415382a600747e65041878210b281fc2e71fd540f634b85f4a0770dcc1f1421d850a087281cc6990d4f1ce43535037811e03721b6c09106d940d608181d686e302441b8503386620f3a818d00d039540be06b8296804f009c1b8502d8072028a32bc5f90cad183e30780d0804f009c06e460f8c1e17e403946158c2a03420a8c05b02b60542815c54106b940a62fc86b68bcf016c2f350278c16034210ac215043d1c7e39f871f0b3519962fc86649fd3005c0688fe90bc53fb60478fec8d271c9c349502583c609e2811c113201d1a8634586a0a043067c7cb501f80aa09ac0f1820c8c1b1834068501d8bf21812122c08704891a0639f8680a0371aec34586089ffb022c07c826f1ff940662e0873d8b961cac39f873ca02f19bc327c7190c9d170e2d483ed0872170a396c72f0e59184e30980d08d7f1cfc35f50158b5e0a741545013853a0a9a7eac0f71fa940461db80dc8bd703d42f550058b5e4012807c06502a5401614e90048ca71cdc32946458e4e1912806c6370bf31c9c2fc500b80ba0542804c15b0389401e07980d0a00b0a9c801cf83057d19fe3a4867e9f7f16bc1538fbf0b81180e39c86029eab166c2e58f550e393f762cd8fdd0ddd3ff602a80b49feb1ce432a464983a60b7a320c05f1ff918060d9818901a2028430587370c0117ae045804d0169178632086490bc217ac2fa869f1fe91a6e30780d08bcf0344305860f0bc2179c2fa869b1feb3fd403950018e4e1a6a7ffc6490dc61a7a7fec1df043d3fee0288f729ff3027c14986030cc71ce43314079809e01e27fbc09107620372310c7270c41199e2f586669feb001c1854fd58116067c7ea461d8e6e18727f1c05d1fc53fce02e803d01d2056c7f8c06f1faf03447eb85f48443019c1104fef8e6e19027f6c1e304a51a5e39b86969fd7034430785e70d360c227f4c7390c193f9e2f08fe58c66071a0bfc08d02fd3f8e0888fe181a2183c2f3862102a13f7e31a86198e7218627eec7490e39094604782509fb717ac32447058e7e1c1210ac64901a217ac309420f841e007c10a4183811a060a10ec1df0439060e08d81829fb30a4c06886611faf1cdc3054fd580a602d27e9c06703c2088203ec06300f91c5e2c285ef8bde1c5a7e8c0210066083239dc73b0b953f3e07f82969f9b03f403c4fcb811a060a7e4c307085119f62da8479082d17ce2f9867c9f073e0c33f41eb83d607b42d34fa5858e11f47d245f18b6214bc2e345c388221b142e185f10e653f1e0e184ae9f8b02ac1cc4fc382e2063a7e0c3cd09593efe395866b8e7e19aa7dcc5cb09623ee439e4fbd9f0200d233ac7490ce93eee25686bf1f731cfc3734f838e9219a2390c2a90cdb172c7c1866c8bdb17b439e85ca8da31c842cd462d8c5a1b0639786c08c571b443a4862a9f6f1b5c37686868d7b1af47dac7490da13ece36887490e513ec60e984c49f5f11442cd86d30e5e1c827d4cfa90b4d3eb63168fab8e5e19b27d4c02f006213927d3c1f1049d3e960e780ab03593d762ce8f5c9f470b1c2ec4fa188f2158c1c743f187da0fc42efc301002e1a3c39b85de8dd3157c2378363071d0fa6396872f0dd10f7e1ef80d707d10496211841f02493e7e03180ff00f13e7623981d69f37045c09f4f6b85d63daa7ccc09107720bac1b84f97822604fa7cac13f005e08427c9c2c50bb13e4606b81d69a1b0ca46864f8f8d3a188e38686229f1b0c7c7c5c50f0b4d3e2606c80db00693e1e2d584ef1f0b172c3798f838e5e1d027c0c1e503ce169a7bfc3c301b90e5623a83949efb16842134f7b81fa075a7bcc0fd1eef018c03c46db8e6e1b6a7bac11302813dce031833f00f517262d885c89ee30ed41f34f6f80c603fc03d4f6d879e1a5c39b86b29ed702441dc83689ed312ec2ec4f6783ae12dc2ec4f6580c60ecc19d831e9ec716e421f85c29ec3159c2cf8f5f88fa0b242ec4f5d858e11f42ec4f5b86a63d662278f578b961b447aac7490e753d4e0f4824c9ea316a42e084eb1e9f1cac378c73f0de13d3612f8f4b8b96197438c87429e93167c2b38f4788ea17627a2c35308a90f561ea83dd01b905f6091817c9e8716a42dc85c287f30fdc1fc8034844f07a41134f41843208c22dfc5a90b7d3cfe1e483cd1739) (q (ReplayFast.packedGroup 6 0x34c14b517d8bde1c92882d1050e4545ee88c840ea2f3175c16f51778b52439a409c8130fda45d62dc916ea2e70aa48b8c6730e6a17026b4c18b1ad145be2d490189cdb0fec24e84689b1339b40c58d88a2db27f44f582f913bd45ae11f873b0cfe0af28b4c1ef03e2169a8b3c1e1044545961b5837122c711bc87d4f2d81120e9c3524ea19e5a12942558ea09e5b3cb42548e9ea2c3040c06e515f83c609328aec3ed08a1453e032914ea2b70ddc1ba8d28a2b31cf47a151578bde1cc2866d0cd06114556698815f1a31454e2ad855f06d145460ab81651c59453e034842aa29b0f042ee50d7820a03dc69742b7873e0cac86b830e855f0abc2c982b6a297015c0a251498a820d628a3d01d013d45163758740a0db012483651439f323dac8a0c55f0aa944fe2068442a27b048424e8fca822304340888d1aa27704847e54fe180ba3f8232ac295058a159c0568278848b09fc14986550489091e13f81dd04ae091a89cc0d70446007c03d51278772449a89bc0f9017144d623e80b3036144ce16f9043098944c626484eaa25f11cc20b4149822a05ea0a1c149003a050a896c5310b8d0b062e58689058144ae1fa8416a25316b4392512785d60c7a892c6310325448e3768706a24316bc392511f8e4a44762f78588a23703ec05c51198d8a1d0288bc6af0701444e2369112a22b1afc37884e90b2a103a889c3f5083544461f98418a21f1c943818548a21b1a0c7d59014a21713542a9510988de0d8c23051078dce12b2882c6c10821440e39585bea2031cb420885910b7d43fe26c84d7006943f61fa8460a1f70fec23150f98ad617720e8c1d101b943de1e284bca1eb1c0c39246878d0e1b5c22950f38c62172a878c5af0e760a7433f82c2a1df0a7416150ed83c6093a875c5ab0e4943a63968706a1cf1cf42df437f87960dfa872c4cb0a91438e1f68454801b017c34f90011fb61a6c006821ea1c3022c07b80dca1bf007410650dd88de119a38ec5070e021c72845c1c52116027a86dc0570421436618590d7a07a01ca86ac5b30421434e26d8552a1a311dc0d850cf807e0c9c18590cda07a01c2865c04d016d432608d900e8937126c863c3fb08c1431608d817aa187159c1cb50c188ba05f285fc3fb08d6123c23050bd81ce01141bd80a2a113157484450bb820e0a5a85cc03d00e51c367c0870c8a3314642d350b788f6176285ad053034d42ce24b84bc85db0bbc17685a6a163068c16dc2db0bb142be1d9831ea15b051423d81aca1570fcc20b506384e2418a854c3a10d490b5e16b85d8a14f00e4198837b214b01c4851d01d014142862af8558a13f15ec2ee4fe58c3a3f9284ec4d509ed426e03280dca1330a1c34d509788f2176284ac4db0ab1424e1f9867ca12312ac1e7508f85c60c22846c0652021422e3018634a11313542ac50878c361812842c4f30b4d420e14e82bca1030dec0504f7382023dca83fc479083541f62fa861d04ed41ee25581c6a0f3188c00b507781f606941c580b6a0eb0a7c839c2bf20e319fc39d506f8d4a18542fa86a100e6001c18441e78abe079a836c40d027541ae0c28146a0d31b8424550678bf201ca832c2e30615418e1c680b8a0c3158413a427783720444805427384ee175413941e7841a079c2ac505f8d660f3a82ec6232015416e7c284eca08f3ed422750458232169a819c56104f140b608281d68caf195c039502b83761a92813c4970bb93ffe1588ff98cea19a27f9c0fd1f3b013c7bb4f958e821bac2564f8d8d621d02686c3ed0e930bdc20746619fde198414947479ffe0c2a300c0831ff1085602f821487e3038c30043ef87de0fc23a2c0691f19178603085e08e8706d47f9473f81da40ca39cc08920551cde23d8f9c8e5f015c7ca414f836a053a393c069208d1c66034904482a306d40a8470f810640b2386c05704191c2619a8d0c80e7016c039406f80b601ba03ac05b00e901c602d807080ef016c03b44ed8b5613b2051c0830145091e043824682ef02140bb430d80c20c32185c0610615027e041809e86b302241ac430980c20c22188c06106210c3e030830e843f017c10f435781120d5a1adc08906b5028604180a08dff0f2c1be42ab8b5e0aaa154c5af05510ab62d782ac882b16b420a44138b5a104a208c5ad08210a9e2d782a68493021c124435d81120d722e0c5a90b8117162d485c4881f16b420744ef8b5613ba274c5ab09d113ae2d584ea80f3019403c46d18e5e1b42379c72f0dfd19e639786788ddb1cbc37946ad8e7e1ab22f2c7270bc91b3639386cc8c7b1c9c31e461b8e4e186a352c737204d1a3639b86a48d131a3434446738d1a19ca32fc68d0cbd194634686508c631a3431846eb8dda1baa36bc6ed0dad1b1637686c48d631bb4358462f8dda18ba381c7190e111c0638c87008d5f1c6435746f58e321bd22f4c7490bd11bee3a487028dcb1d2437d468b8d161b9235dc68b0d751a5634586948dc71b8c387463f8dc618fa370c70d0dc11b3e38686ce8c731c3431c45e38e72178a348c7390d21172e3a385ca8e831d142e547258e86172a391c7410b95166e392859a8e3b1c8c2cd45e98e3a166a00bc5e9002d17962f280168bc7178c00b421d80be0872809c5af20253e9e0478fa69f37015c7cd436981220da205ec08b017902e604580b889f316cc27c436b8122) (ReplayFast.packedGroup 6 0x2543bc87cd0f36025c23a809b236a211a04dc7cd235e1e6c14f8171013646dc430409b8f9a0244045801b011e00ac04690890abe216c1ca855907ae136c29987eb0426080c72d409781160234419809d0f8218c4423408182520a7c04a87790122023c0f387cd0b361e54423860d106602043e18860810302540f3877902520a7c2cd860d10661e5442387cd0ea6024404580810036023c015808d2112216c3f58213040639446b58ebb1d5605cc0ba809b012e08ec11e91ba8c6305c46a6460d8122022c23c860d0eea2182306c7cd235645aa2cdc09503ce1f34094829f108216b42cd860d0c6245ac430471d8b76133c7aa46318122023c2af8559098e136c7aa85bb10bd1836048808d07d60fb486e88468b37036406983e50ef202540f387cd10aa20cc4208091011e0f2c2cd88612112216c17e8f0a8b3708fc77c435583fa13ba1a8c2190e390a8e1e48582854313242d58f5483cf1de42e4414f812202342388464826704cc6a283751a8104ce1bb83791c6904a604a87790b92201a04cd145095d02563bc91ad01221d84390859b22ea1e3c3fe81e70f2e1fd43a785a901160204047808d02e20fb42e5873b0c623ed437d90e308a202543f8809d06a2352c69c8193032208f4099812920f2053a04ac3a702e21d3c0458081011e023423a877f100a08fc1aa8d4b1c12469404a8099037a165c15182a10a8a178c2b8860c83cf1e543fc81710122022c00d808f011a399c6a6823f013a096c40287f103ce39423bfc09101161dd62af83968eaf0bf4274459ba35e1ff43ab91af10721ff414f85b90b520244047877f08721dd42e9847d08e220bc42183ed0b3621443e1c23f06a63bda2cdc091011e42242ac884b098e0bf42cd87998d8a103a3bac2c70ed3022c014801b011a05140d747578b7246bc163808b011a11ec0d781270fbe45c480a47218ed21c843ba85a90f32462c3ab47998b52022c04682c708f606bc09385cb0bda19cc3958f63202a1d923bac721094645643ba47218f1e0b1c39047698ef21f0c3cc87f50f2a1fe40b881850946034c04691910ed11e660c284a30b520a7c2f6872b0f323d0c8c9907310691e668d687610f861e64048808f07e6109c2ed85570ba6105a3ccc5a90b961a2414f81850f961e543e38799057d1f2e8b5883c8f8f0a7c8b547c38ef210c4045808d1b1244023b0c7c30ec21f1a3e4cdb51b46062469347c188d646d23c5c5a90862439a3b0c7c30ef21e543e4876108f611cc3c581710f951d863ca87c90ec21f043c5817107e644bc3e5c78b0ec2034c04687cb2323075c0e18e408f8316a4045808d058e46bc0d787cb024e3d8c3e0872b0cd640523e3c7c10ec20a7c2d487c7087204c415486710ce61b1439a84111ec60fb48c851cd855219cc39a85bea397022c047827904e615948cc51c989d6471e37a866ea38b0a6c09682a8a3870a6c15451af858e022c04691aea38316e42e04fbf85363efa8dfc47308391c862d487d10e421da28decdaf0312347a8ddc34d06a23fa2892d1250b9520062dc85b7100146e633690128ef31de415c51b7847e46928dac091011a124c23251958e5a17023ccd1950f3146be23b81d3035944062d484310e821c8c36291008eeb16a43ba87f51072462e39e8f628ef31de416382d32159400e14d880f901e0aa26d9c5af0e45364609882a90d8e1fb2407c5af0cd9202e1a9844e8fdb10cc3e9c3ed08211c8614e8721011602340938131035e11ec3fa47798ef200a400d813f22211e56048808d08da46ba3bcc029003604fc0698f77235a022c04687910ef21fb43b4878f0fa21fd414e82a90ce218bc36287950fa6462c04883ed0ff242fc8da87fc8fa71e3c0698091037e075c0c781710f2f42fc3fc479585a636423c8c7910f2a1d9409a87748f2b04bc09687d88f231d5c3c681310f291de63bc8029003604fc0158221235a034c3ca87912006075a3c8c7af0eea034c00d8f77011602346c887d302ba056c65247798052006c09f802b0442034c7bb91ad0ef21e443ab878d0f120a7c15486690ce219d436282d30fa6202c648815d08220fb48c9879690170a7c0ad81670566164420847d39b62325411682d11b651de6014801b027e034c7bb91ad0ef21db43e9829b055219c4362880f05a60244045808d1b2242fc40583ed231710440ae815f1929203e3b680d3101e075c8da47798052006c09f80d31eee46b4045808d23261de480181d71b22462c0b891b51085462e0468c9302be462a6c8cd911a3206246c95003a35a036401685c7204e125c169842b0986144c19c831e8ef30a7c3b28779055205c480151b58866070c6df51b3882246c615486c78ce61b1a856c08b0052006c04690ad034d46be1fa8466a35b00a4807450d8a1a169a8d5c5af0fd546a61e291a78e4a17bc2c151a5811e02341618c0720e1468e162808b0036023c0158f932343435413d47178e2e1c928cfc725233b1bd4274519b8e0615128ccc01b005608428cbc52d09ed43d687a8544a32b05c4422519381220234736519181221f2485f87caa31f132c275518d8bda19da8c5c08b011a36b4725818d1aad41ce2d484310f2a05c48395189892e12fa8c3c29d0e414616048808d23070fec2335181807201c480e870e906b20d42188842a2b316b421891589aab06340c38d54a2ff))) (q (q (ReplayFast.packedGroup 6 0x20fe21d842f103620fa8eac0db01aa01a4722c3e71e69358e33582ac8277063409d4d519aa239140c58d629aa306340c38d50a3a70fcc83f51a586c6154a8a8c56701660e6286cc2e706ad3f8e0dc8fe2a10f1cac649c66b054d31fe63f8c9518fa06246494c7f98fe32040c58cb498ff06340c38c7e9d47080c277413b8142421c09d4df7802a001486c4db586560cc46fb482999420c8c64f47f380ca018c6da47b58bea1a5c184479d84221e0e2b285d88efb171c751877d0fe61e0c3da876f0b9220a48a882d30f391ed63f985310a5e20a48c587b490533a8c41487f300ce006401285c9042246943ce8ea705ba08bc76551a5845608b48d282dd1d6d3a8e3be8783078a01a403183430f4938de098841490531df43f985c90b8e018c011801910521d6c3cf881b028a1eac0988ca49053019c0318ce900320094414821119b608a41688cf68efb018c3f9878300d217243be8d0b0646341a3bec2d30efa01a4032832b1c6e056c751477d879a1df23f9c7830fe60f140348063068545462958829079a4542867c2e3219d47462fd86cf0889473e0348065085146ee14d91b783fe46b28dacf85226120a62958531105146ce114822b19ed46b689891aba38e0a9a3f9d1ab10361fca8d5c77d0ede206c2178772a34b019403191a19c32336c0ad8e7ea12b08b40b28dc6907732b40ac8c9a8f3b019c032806319d2387c0ad8e8a8f07019c0328063004600642e3879d0f0633a47768e1f10761ed40ab8ddf1036051241dc0db01aa42523dac7630eb6019c00c802504221e040ff8ea68f0701a40328023003210a440d83eb028a1ed43be8773085e1dbc29785310f051ed6033806500c61ed465581651b2d1ed6033806302be056464c47838eb61d9c3b187810f0616bc14d81ff099244c42dd8fdc8f3b171c3ce87b5103701a403283f308511ed63da852f0fe61df43b9842f0edd1fce3f98437086620823f9c837087a206a3dad18b0f6a4544219883b04321fca8a8c7fb043221323dac7b308661eaa3cec5c900c61e743da8d10a12b14c41f347b580ca018c65980690046006421485c707e6051465287b5231605541698cce8f6b036c06a91508f3b01a4032802300321e7471d84290b8e0fcc0a28e0502ae462c297852b21291e762e4879d01b6035403480650046006421485c707e605146ce87b52316454629783e68f6b01940b08e1305ba4544116879f02621eaa3cec0db01aa0f9c2e380db01aa01a40328023003200942978531231608441f2815702b610a484981451b7e37440eb87b504563d843ce51978d220c028c9c7fb109a08643d9518b8eb6462c3b3519199fa05746574db59b6a464464e806500c60554657519180ca36d40318cc69b6b36d40ad81611b3536d66da81571c1d33e61148cf8a26b0b2489a518b84321e0a8acc4710bb1441e36390149d6308b41158eb090531fbc10c8828a1c7085486ec015062142563b7877d0f02419c3b950798aca13fa839c4d30a49419e3bf91069f5f17448d04f8d8bf61a741958309000e01c277cc281042917862f0821e9d77048408b81aa9d5711c40d84e6785c60c941844e5b83b63946144821e9c6b03841d3844d05ca0de41ab86a90d5617e4349860900e60c0c0fe80a29c13051409f847b082d033e18580cf043d36261e790670d6d215e02688569ad70e741ba835706021a4c3544d4b9f120c7a6a2c3c1063d350626d855a9a73145c8b3445d88ba3f2a4c2c1eb0441217e1fe82f30b4d216e22f8f6a893711bc1af849a90af03d403d485180ae13f2423c8070b4d210e25e914f07a920e623a80dd106b07541ed84c090670b240d690d1105f04547e54807877a1534179836a900307443cb47fd8e4a1c0c2a147f58e061b523f0c7e10fea21c409889848feb04b409a88fe8fc322cc4a6812f15691ed63fa87b503f61f823fac20303fa1e7a3f8c067044600ac06e47e58e561bc4274462b853e05c47d741918c5606423e8c3f30b4d1f2e027807c8f8f14dc2e347c38b2e0aaa3dfc2fb0f73132c274479b8b22164c8d9479788ee13023cac3fb08c2449c216478f85f213a23bfc42f05f644523bcc1ad0356014c05c477586c60e5a3b0c4d3232d1d4e35886f68e9f0274390c7250d5e0e0a37fcf8d0dfd18c62b684cf0a8518361648567016609e22cdc091011e42521cac1f3047b16bc8dc41e799c23b3c1938ed082531de42e4809501020b143bc80d90122022c04781290a6a42242b2857f04f209ec14581f303cd084e7638ed30a823b720f3c02b0442079c42f88070f7e218410c856d1db9079e40085c10e561cc4335864f20261f443f28f410f4104a604082c50ef20244045808f042604a40f390890ac215643db827904f6155c263828b03e615ac2c2823b09d5079e3dc80d90f7615fc2b68f1c8253200404082c50ef20364048808f02523bec78985c10e561bc40f3857f10ba150478e41e78122022c04790890ac2156442b827b098e07cc27541298056088404082c50ef203640f38129047a15fa094c02b0442079c0948f1c847b04a4048808b011e42242b087ff04f209ec14581f30b0a44c411dc6ed0e2904a6048808f0ad615b40948804842700ac110877910be201c3df81e784323b6a094c5610aad026e269809786321492040c081012b079c40940818ef2172404091af0252) (ReplayFast.packedGroup 6 0x1cf2976c08d011606ba927cf99249d49de93b8396a5d71cec7da8f44a5d30f2c7ca52e7851e2832972c3c906f94b8e0fd82a6a5c311ec85547618ac61d8296fcf81041947be09a91eea10f421c8bb52dd881e1b0438a52db83f64a52591c5b70b722c8a96cc3cb223d44ae2b184fc9ea311b4895409983860262649cf510e56165c64952d78b2646aa96ac1c3031d4b4e2d790f2a5a3080c0ff89a0a59f137c2d352cd840607fc4d3499f8406267a965c1fd24f54b2609391c2a58f07ec50750878b26421a8e4d1c905593be60778ef8a58b11b41fa805708354b0e2d785eca5831ee43ccc7990ded3f1623e8fc4a57f3e143dc52bd8dc61a7a95dc2fd05f62d7a95cc13108214abe33992aea56f0fb48bd52b585361c7c88152b385fa4452958cfab255f164c153479b82621e6a956c23904f54aae2188b18a553080c93d52a781ee02d28d8d1b108294a0e94186f6a54b1b9439452a3853616ec2f452a18b6e29f294fd1c7055945ee2d6917aa53b04c4436529b8632109294cc5b70b814a5e101929585360a9a8f7d1ef0b954a4e2b58520a52310c4947c1350f354a3602a80b6a5170a6c9405289a38e0aaa942c6f70df219cc362928505553a76218879b8f363a72943c7410cda0aa436292858b32104a941c6c508294a060f982a6a4ff0ec41b55119a232105293ec2eb07720daa93dc4cb24f33e1427547fd89961ff293bc37107620e6293ac1c3228949ce9398b790882242a939c43b087e23a27d9cfb308a949c61629246a4df16a42d58ad2905720dc415526da3ba13fa877c16921dd4656018802102891c1e8ca8706a4d70f6406e526982620aa2933c3fd0069170e09885c2a4cb1bec388526385e60dc27c1cf83210549862d79186a46b104c887c6c50ded1636887858b0b1a15243fa8454a21f1cec8878fb5246943a62db90e90c61497e218843516f949762d084249d3b16fc395866b0d7e3a72843d0870b89478e2f687230e563eac8f185c0a4b743cc0ca52598992467a8fac52b23e9495e88c8412a4ab1c14929c7130b051b462dd86d0a4a3132c916524fa01e10b2926c3ff0b4d492e0128252a4930a5413e52478b6217621f4c3e90b89491610584fca48704d42e5910f0ce6165c15446d18da21c1a920c5a90b5a2aea91fc1ff1f0d1f5641b87d48f2720dc3c9523d8d8e0ab2703c5ab1c0d48ee0f482529e53094c017817a9d4304540a34e9d882216641544e078996443a39ec73d0b89370670384a509563a842068dc09c0f381c79484a71d3948e621784311541381e2068e07094e36f291bc431086622e26c4c0ed1b1120ce23b88329c6b00f471a460181ca1802495c3bd12553ebe2e68fae9f1b03b47c64d6b85ca35aa82bc0e920ad0ade07682b6a443022c91051f7808647da3bac46f0ee91f462da87d0a103039c84050a781ce429a39cc3a90e71486e1ce921aa3ff01048ff515188fa4542831c0fb20c51c9e07f87268e1f03843874f638b523d8a885c55d221541de02990769f4f153c7d345e18a0a178291ac59508a948ce1e584ac84c7080c131479783a61e5a918c52b0b8d48be2d785caa45b07fc275522b83fa44c2914c02f003a0842913c2ed215d48960078308a1d343a42df51e589aa157427c5153a2a615528abc58922ae17128f0c0eb0bc10c36171830c9bef0ef42a8857e8bc337dc2f04e4b87f612742124d69893a43ea6abc057028d345e6ab8d691c95344e26985208e13478468987091a2d47868f291e0a4470bf417d89dc88bb048c22e522180c603d47bf50cb81ea432a90fc3f508c5487626f8034a4370b941ba83569277144c6a2492b8aa2459248dc91b125624c40ff893a925707ec0fe894c9237246c4958203123948660f58222a42f0cbc1bd804501ce0e7c1718e670d32400434886b7060210cc1e7521585c60e7c85e860520020c223f2c5b709921f942e04e518a0a3942909c47d036118f6302863d040d48460cc80b6a41f0fb4207520987da482277cc1db1df1483609391bea28b4514259520b88be0602845c0e32115482635f840e9aaf06340c38d56a3d747ac3be5207836a4816086900aa40706f480541a183421762900c0e9039547fe0c680e3014147f623d841c8c53186c314413b8082038c09d51fb8b42106a8fcc06900ce14928fbc25d014547d626984f6a3e7121c3458624a0d341a434e51f180d201942d0842ca3df19cc15651eda0161894345848a906f20dc8f5c481229d47a6075822d0502479e3528fe10bea000c03751e5865a0cac79e51d783be08526bcce63031235e28eac203055a45c68e384ee8c830a143204ef984523be2722c3f3225d343e8b891c2906f20dc647c497229d20fe6878379191d20de40d8e45107e1df4429832101b603540318837086a475c683832323a9475e41f877d10a620dc21a8e45064e0cac8eb4e45907e1df4429832101b603540348063103620dc21a8d0b1e420cc472251e38b260aa28f0cf37066a3ce2005c69d2002188c34d800b201520fe251883e846b19bc3278234a3ab0f9c688483fa3aa0c8406d80d507ce20fa8efc4d309f133e62d0842899db33e4676483f879a1df4031883f1a21477629e853b09a613f28edc0d50a7a159414b43f1810a0fc28ecc4c909d147568ea832d064e0f348ebc32101b603541f38f26a3ab0f34190877d23aa)) (q (ReplayFast.packedGroup 6 0x203614f82b08ff711ec7d147f385721fca3d9c06900ca0fec24e842c8bd30a742f4477d8efa1eca3eed35b03e608e413a477d901a1f7441b88210efa214c426852d1092464c42784cb20a216e43fd5193901a15dc9cc484d901a01a403393b30a491df641b8821101a01a4033877d0a5e12048f88524901b464c429884d106e20843ee912d109213240ff922d0df219cc809880ca75f16dc8b75399a75e4e648c9c84d0b6e170439486750ff6464c158829f10194e6641b882100ce01a4293852d109214a426387fb0b724e629d9c06900ca33e29d7c853265e1df29ccd0510fb94e2e28f8222a40f0554903532181664e62937c567248947de07291f68eeb157c3ba511988e24c82866c565271542562d7926e801701740054393845642521c8c3930ba60e423a3c5050e8e39427c6c331007e01c2002c6470bf601bc002821e8007056c7c6832b0c4605440098003219934360428fe2962b16b488c4b018b5617b2402c29501b916fe2df93ae9007125c26145bf8b7e2c0423a8803231116fe1e288052766125c8138d0d15ea15fc2df8b270b8e144c585c42b119710943a4c3ff201d16fe813856b119611042c187130e2a1afc3968b150b7e42ac2c8874916154ed6027807a9a1b0f7424b8d0ca7670edc813511da23a1702686d08d0afe0c642154b1588d611cc58a8d0d16154ec609a9014a75f409c40185db09854eb60829010a7573f0c7d6cfad20294ea60ea80dc9be704b48e6480385a6200a591c35f08c1200e401880503aa037424c88cb0bba15f41db8b23097918b61f6812f082218b47e14b2388e62c2c2e48b2708722c8c8bb4cfd9be633f40ab8e2ea74f094c13d53a5815249229d1c555272f3d4c2944397811602441cb50d1858e074c868530387da104a57bcaf726054e2e26c820909f13bce0d881ad022a452a756c23f04bd35fe1fb841a9af735ec7798d7f04b63ada6bdcead04ae09746bd4ead9ae60964756532182f24e2a86fc23f0579420602290809b3b00bc86f4b419b3a2cbc21a8b409b3b10c49d14cb3996636fc652815b1b39384e4fd8219174d32ce97f8cb302c2384a97fc15502ae333a933d39f145d0bc61788368a483019408f926695ef4bfc21d8af69f1316bc9204eb1877e0c7a201c471080605e4758932108cd3ac6238939708c60dac0bc8f888f4b20dc66a87a495ef2bac577843115ed33c601d807099ab33c466a8eb11d4908c60fd8230a74710ec59553a183f6404a9cfca91047e2b6299ac3fb272d33c69cf8cf087c30ed41f0530ba616238c21f8b64a61710e421888e6a3d3017c8f443c7878e12ca97ed30b25fa4cd45d5539f845e08a46705303a6062c32678cec91d6233c29cec477248d411608b9044a73716b47ca539988fa430a9cbc47108c14e5614e829b15c54e4e2d3811d08514e261e39388a723284c10c8bc2a71f02a40d6538d83a203740548832a717100c231538985ee4e1e2178f26a70b11dc2ec5383859202a414a8278a703074c8c451c9840647228b8d171054d4dfe80784288f8b20dc3e2537d84720d2c2a4537b8996150a013c3bd004d4dce17e9372a6f315ac8135377892e11dc2e482d3097d43e687c873aa6b34d6413253758d4e1ad29b9c2fb16c10d5617d8354a6e30be41aa536f85fa0bec5ab527b8ada49ea9b6d17516314b5e23d841aa49f4cb492742998532203a90ed2d709d513762d384dd24394dae21892eea6d3406c1e753678b561cf29b2cfb522b94d8e25085dca4f716ac2f6873b24f61c4c37d858504ae4d6a7a7cf4f0b894ad62dc92b49e9f3d3c8c753618d8e104a7a0c2fd05f62d62328c6f90ca23d02823d0470ddd009e0488026a4d30a6c934499f83fe267a9afc1690355419e2179066a28b0f2c8a2535d82ae38b29adc4cb0a89471e0ff91c6a6b3197c37c535783fa21e28e3d295238e463a9aac203235746ac8c753538e463eac3769351854e165c2755067879a419a9a7c0fd0361494e3bf9252a5830bec1f692c0a3371c94265919a9f0b3e1491552cb8b564b2a9a6c4cf0b7615b4283c2190a0d49ae250831508550f461e8926a8feb1fd42a1534b862a15fa9a4c5ab257d4d1e1a9837c8f7f16b439186ed0f7d4d1617e87b8a68704c4801534181fa01fa99fc5ad05fa4afa954c5ab25514cf62d5927aa21f443c277511785fa4b0236ad1170da94cee0d581ad2673014c0a253378536364299ac43d16d94cce21b8a98a66315ac997c4810bb91c1e2db87070c614cb61dd836ca6570a3c2c2532987fa169a993c6190d3143e67da84509f770bdc1e3842f1f76483a229c3531e8a114c2ca848121f2150a388c6e50e214c96098880ea6470fec2d3532187760daa98fc7310e02141a98dc4d326354c7609887ec8f3710e43cd531b8632148298cc48108554a4e18c9292812f134c2968096a62f1abc36153158b7240627abcf5722b94c4e1f68f44a6230d4c2c6530ba6164bf2987c431086a10e4473530d8b7216dc584530b886610dc5bf5309879a4c1e147911ea60b0a3c12f5303963e10bc57b5301853616e41585239a4722a84566842f157548e6980923908762a52980ca99086a2aca97fcb05086a2bba97ec90f11de10bc481476f906e1dba88ed11d0e614bee1e583cd15254be61b692f787764bd61de85dca5e7133c2b68544a5e30f2c2c152ef8b52) (ReplayFast.packedGroup 6 0xd4c3fa844e9ab3096c12c8dc68b3715842cd47fd8b561ff26a8c5671ebd3506048808f1a8133be8de8d9e99a7356471e818b1b5d05b680093ba82d705ac0b68fe899a335446d34c87990e334464182571911334612c825b19a5321e6438cd104ba33baa17c4db285d520e1fd8468846b08d41555481806651fe01882a4a3f711e48fd912aa49709ec925903686bf0d7c2488460a8fb023c0489088a48b1594922547b84f651e607c80b6a8ef1364104912aa7f712742ee47178b521c5a0e6d3fb039951a65ef946918e551d613485eaa8e73e7c16f5471921e0f2c47c5463a8c62aeaa37c33118c551b6452946b918204d4434436186c2154aa34c32b18d5518e17e8aaea08341042ee545ba7c2148a7d7c02b011e006c0458faf0101512607680eb18914b1e21183429f7f16e47df523fa2ea29e28e7c9b5158e07f45134c11a5a24b1c5324be78b6616c429a4bcda7ea01c2421c5b30b6214f23f2c6970d911e462d887e502c61e4415c8c108f231f945e68439239e10fc3c8923f01fa01fc5f38843289151360fe8a22a89316cc2da8ba513f607fc5594be781fa01fc5f39462a47f1f940b291b98b6251225e6c16502c6049c2d985b10b6a48fc8dc944d25fa280c55d8baf03fe2f34a2d8bd728c73de460d4bcd8b9e17445e681b0a8b716d42d88abb0b662ebc50181ff17ce512615c8bd497cf414c7bc8be718460cfc19e8c1f242e30728dcc127237148fea2d9448a373074c8688bcda0a62f323f2c7e50b6222e42da8903081a16cc48a923f111d1f963c885b10b6a1f9445692370ec6518c45847e58b6a51a43f2942711051f96218840d28d251ac8dc87e5121951ae8e7879128c551a63c885b30b6a1e0447f843128c6242aa33d03d277551961c380fb07620f8aa31c5cf28b951860e984bea8bf12042124fdd9fba13a2421c5cf10860372a2ed027275b42cc9d69188a8b716c421c8131025e254a627c2890502313aa2cc1db28af0a0410f545582e22a5aa29c6970d1d51461cf8f6d2775513e0768f8c931b263409a8baaa89b16c421981311599210e24a8842a89722e41018914a89316c42da8abb120604b44c452ed931204c44a94791824e173c2e885b525da1e42a23c875131210cc4c651cf8b3e473a9ccc0492731511614e82c3847e0b0a291c5230a520c6429e54438ac2510626d8554a87f11e49e545078b76141aa1ed017046150ee3728668a873136c949c5770aa946e64439293121616ac45888d703fe46e23eec28b0fb942de2da82c9216d50de0fe918ea86b080c6495103a22a440aa19c9850a5150c62b591a6a85f15dc290542d80a602f2a14c0330441509e0ff8c92a5274a4ca1484d30ac613da949d42f121e509ca16942909a616a42f6871325261612a13c8f311ce0f24a1694270b1150bea1485c6a85b221c2699429051e4f9c44e542b8aca13e2782c3311e0950a6295890f0b524c5446254278bde448445854258aee1772a11c3c30776434a766c5770a4533b61fd82f0901b08644064cdd9d9a33b466e4ecd9d9a08b41158eb89d9b3aa41178ecc839312a40e4542180b603ac13f90488bab174c2ea81aca7f34fe41178664a83f16d423685d8a83b11ac23b8180a82f174c2eb8278a08f0fb426582fd09d20d4c8234e418b5a16bc4564d4da82e39046a6541b8ac613faa0cc1150232118aa0bc18d1a9935260c681871a9139a604380851cd117861d685e0a82b038403954139d7a3bfc1148edaa82312f408284be9c8716b42f64d4f9a9e062c0c38d609a9f353c0c68e429b4f369c6954dad9a6236b40c48dbea81f36940c48db69b4f36e40c48da69abf36840c48db09a9b357c0c38d4c9c83062c720540d942e26f410189a6a81707ec0fe8ad2a813502453d81fb147550260ff81fd143918f6021825d0c7a47da9fcc03d27f1464601e80709c5f46440b3815b1c5d32b6656816702b638b2656d40b19593866a0481671c31502e0ae8cf6a813336c0ae8ca8a80f00bc09f5405a08a04fa86dcf8121b5500e16381aca80307a428a8222a7ff121c085844b03014ff68b4824c8ccb199414953fba01a01ba9fcc22f00dd4fde31c81caa7eb17ec3678442a7e70b9c1d2830aa7e300e403853ef813a228a9f6c29f057d4fae34a8608a7d30144108820d27cf159427b53e5859215849ce507b81e241ea9f1c4d30a5613e29f0c1e904414f7e0278144842b003c00a8214a7bb0fcc21350918652424290fc55d243d4f6e1ea84c2a43b11b46b44c939926163c90e4c939926170295ac5af25694f662d591770b1e49e29ebc5dd27ab12749e9c3bb06d14f462d28426a79b4f3444e843111354f3e52f8a670866228a9e6c43f087229629e5c55f248d08ee2c1823b09d14f261ff84289fb303cc1d08fd88fbb132c37a87030fba13aa92ad2550a854f1e24e93349f6f3edc228519b8b56466a9e2c5051e1d478614091e08343068c0d0401785ca012c00b53c3883e45a29e0c19b0301183e02d860ea77f06f490253bd8756399a9ddc3a505ce0c229dcc10f036605da852c33306f242920f8c251049a07c42a95057894e06dc82b53b78236482a9d9c2cf0bb14e66171832524a71034180521f89aa15528f8c46d243d464e1e69252a0a31afc3514e1982b63862429c0eb00e5213e1a58552909b15441b54849826a470a410c29d057d)))) (q (q (q (ReplayFast.packedGroup 6 0x348408d811f29da524c6978d37076a0ec423494ff0a4e31f407580e9294a3492293cd1b29da34bc1d88d2d076a34cc22683b31a6e52ec68e80ef1a4a2824686852694133484a768d2f076634ac2828a08802b4f3c1cd82891a42017c08d8d1b010a0a14309869b0c2a3f6c80086ab22ca34dca7c83b9076234ac697850529f6005472894ffa95653f6a608d24a9f70e6ca59830aa9f3046c68d8085050a0e6c1448d2100be18543559165005e094c1aecd2d1a6e0e6c042828500be1854355869b200214fc1ae844d1a660efc1da8d2b1a5e1414173830b07920d621aec39b295a0d728b2c39b005e0f041e183bd1a5634cc696844d05ce4592a7bc37106d611bc231514397ca53dc69983a71a5a450c2d354f797ca108c69594f7074a34b2a7bc57f29eb15342d35493804600a406f94ed01ba0edc6975191823a046c1d783ad1a66049469551658c8e0d72142c285051300bc11042859a420a0469280290512008c06e82851a4600bc14a824c851334841448d37050a348c017857b04a5153e2a785a6a2870ef42a691649f1b34a463e84a5074253b47c685f50bfe1b6c35d873f06e63dac22584849c1f016c25283a129da1a94359873f23220dcc7b5844b01a107ae5f28e0f1a6607b469884a51a6e07a46918033003e53d418f83211a52524c8a183fb03d5524e1d183c51a5a380c8c8854105ca524aa7acd371a46035c1dc83151a5a156c2a094f500f631f2a7ac4a5066a409c5be54f387460eb41d48d2f1a5634b40488718a99b08b44294e5b895206dc695839f1cb634c2a5bc09107760f14a658342a94b52dc68e53ff879e0dcca528f6aa32353b41e28d2d1c060e741e7460ba9763474031860b1a4a03fc8c88d348c17057402f8089036e0e8425594ed0502182c30a8fe31fc2061434593ff1a35529622584869a1b0cfc083807e902b03a40b380708017002c1844745820201fa088c111004234d47b9872780421c9c69294012976347407782eb1a5a02246948d2f0722380c1ce8d3109560cbc1e788150d66529435241119d620444a5e8d2082230efc2118d19083e3ac45f281111a5e5334a768d350a261d1469b82891a1a44f468d54cd822234bc1d194cc8223108c08894cd9a6e24ec69a4111a976347468c81b5299a0442a78c3351a6153be7c68d28a9db03c4a7054eb804201eaa74c4a90915539e191908ea9cb45a412954e381de5386a5d8d1ca9bf145c11154dd9a3252ec68e94db82ba34c2834c3ad1a6d396e83493bc84cf099c14b4743850e34dc13f8d251cb61d0aa6cd3e11a45535e081909aa9ab0e741728358a9a70f042bf4e67873e1adc8008e66a32324ec1e0802d01b91d0e07f8c7d020634740838d2f0e8634848c894d30445464607f8c7d020e34bc0818d1d0e863484a6a8d2b2322088aa6ac1031a3a03fc63e81071a5e037c001519181be03fc63e81071a5e040c68e87431a4200cc0ad81b501ae2f9418f83211c1e34c48c88d33095617d436d848aa9a72f941cf83a11a56383c6994743810e0a14115874329a30e841d19499a93234caa67c15b27f3403c68c530f84fe095c9fc4f65837a06ec68c90c91a35396e28a8d348e8f34bc34fc3391a69191e29f8252822304043a3869f1a560ecc0888e5b0a023d949878d348223018c323862320160444985c08d01b9396e72d904d1a3d1a7e14485050d3e4c2c694469f8d3a1a7c3118fdb20160046008821e8e8f0c8419d8d2b1a520b8c1d6930b0e8e1a74008905ca99b533419f8d34a99b040403d80511a3e08a48de8d24a2730cf428b9139063d532e03180ff01b9532601f8d2882db52cc0b654c79a6653162c0949882db456c078839d1a6242440b686b6a80309fc14082831a463484a008d36a987160469254c185a2349aa5fc33d1a6952f628b8d34a9770b4c69354b98b0234baa5bc2dd1a4d52d60768072a9670ca469854b1875a0c3aa57cfd31a3d52b61728d28a3af021c8eb54ab845208b469a8d1f18fa16047fd8d2ea95303cc144822d06561782a53c45f1f3152960da84231a31528e08d845f1f954f3e9e78d26a94308bc68f549f865a34c2a4ec5db21ae526e2c08d36a933176c69b53cfa192346c0d993cd85a63472987c0211ee54c2e28282e3075a0c42886d10d10414bf6164824ca0130b2405481b09d333a64683832b1e4d3a6619183271a21385e97e8441a6164c3c220843b11f9353621c843f17491f266a687c89c1f107c0f54cc79d32331c0af8e0e9b27057c0b281671b2534ee0749008926f24dc12d82571a7d24de69d82591c2d24c69e693ce90cb2194a4c8937026224c2a4cc12d025e288a432c89b10ca04d44485497a2b637ea701d4971c060de4697549786f60dd4696504f8b66413aa4ac021063d46060709180828f014c0a354938d6a1a9c1ac549190f2220c09a8862a91f0e1c93e548d9fc2002c00983089d7b3af476d822b19fd522ea4085a6a91321cc4c38131129d0f8653c8a3904062c621c5c0fb07160f82a43c12102f55216206832511c546f607f807e9ebf11c48c14e47879612ca6d6c135101d36a62b18f5e8f1b0fb409784108cc71f6c3c687d70fd20d4c3314d179a2e36b2331c091011602343318da91c8e06346a950338116023423d94029b530244045808d0cc636a27afc479072d38f614e8d909b4f022c04790328feb) (ReplayFast.packedGroup 6 0xc440068d2e8623178469982891a5601a41d1839d1a6e34b40488f7e801b0a246958069001a34dc1d48310801b178469982891a5601a40068f7e8bc30a24695806907420e9c69783119fee34b20a6c005029a4fe2144c00b18fa527c1888d2f29fa00b46908281001631f411694e30bc20a22188c30729fa00b46908281001631f411694e32952194c195839f1a6e179c691808f01ba019468c860f0e9a0c422f3c02d1a42002c63e94fd295234dc18386530bce183c68c909b011a346c0dd835c8c1f06f41ae445788ae06022f3c02d1a42021c1cf800b18fa0caca7e8281045a538c188c05b20dd07ae12b866500e500b603394fd001631f40f58d2f1fee34b40168d2b062208bca57402d83d634bc03383b301ba00b469a8517067242ba188c1eb1a5e019ca7e800b18fa179c69983b5206e037469182d71a6e150430783210622347c8b38d410f75183e0058c7d293e1e9a2f3c00b18fa527c1d2808903d634bca7e94e3001631f416b8d3705063d942f3860f0a0200f48b38d1e83d734d4a7e81eb0a2a526a0f5c1eb1a5653f414594c304461b8c3f841eb8a2e07ac28b83c10fe11c9e1f181210c7f159c7c9460b865652d2103d4cf1a3905b611581db007a52d4103863f0bf9002e0058d34801f0a0c34d400b9c1e34bc6a58d191ca234dc0058d2b067a144c49d912700661c9c696938b1a6634843058d30801705b469294011c1e34bca7694bb1a3a352c68c8d31073e06d40ae83290016003ca464e5182da349470794b880170574194800a82db03fc03f8d291c1e34bca5d8d1d067a34ac72d816d1a6652dc6964e0f867e1d126a5c005201d002e0da800a8e8f0e7c19190648ca734ac690828100c253b41cd85811a6e0ef41e18d2d1a66022417394b30ca51b8e69b83bd1a5a0f0c69994b305ce022403094ed073607a4691827f0ca73d947f541eb83d6537a30acd290c270ccc6984527800a149a2a6c22d29c600142fc80770a4f403c8aa448b89aa13f2188c03d0506538c2f080731a4217d40338653048e40dc69142d78ad60a261e28be3234d0a1608382d70ace0a5a090c3e308ea0f9a088cfcb1a35042e0db8f2c802b041c808400d800a00ac00d802d012234b469a83a51a56144c19c8d4a800b2f9401880051a56044468d8121024600341cd83ad07560e9469b8d331a5a117ca7a8370801b53840068d370622383c699848b002a3464142810b036a536c7f0400da9fa001469582891a4214147078d330916005468c828529561534006448b804600a406f94ed01ba0ed46974311805e021c0448d231a5a08562a88252801b003410a83108223122c0888d37002a346404280051a560a1401180292926149c06e94cb0206041c63e8d1d1a5e056c1cf8fe28a4f044469b80151a3206e404280051a560174142839b077a0edc30a8d2d1a5e1a84309448b822234dc00a8d19037202140028d2b00ba0a1469294e30a4e1854350848b077a0edc6968d2f0c270b9ca59830889173494a7180151a3206e4142808500ba149c30a868b1a4e044469b85db1a66005468c81111a6e06e40188be5091a122c225844d1a5a0dc41b4854b05a60b2c68e85d909520e146974527822234dc0028d2b07560d762ed8d3282230444a7194fc8223001469583ad0512348428280151a3206e4042805d050a184c30a8fdb0d42530469294ab06b9001600a8d191a4e00140da93cc800b1b8c6908d271412005468c8d27022231f42938501050a042ca71822d05a634740ad905d00091b8ea5e85268223149c18c86e3002a04441ff84268dc70054a6e452780621b8c18f87470dc6005468c80230052383c6998527036a34748b094c51a49149e00a852718fa4554a768d190216402c31185fb29dd149e01886e30a4d383e1ff80151a1b120421346e3802a3464142810b07360efc1dc83b31a6634b469781bd011253b4a6e8fe08a9b06d4a704527a97e0c7a1aed0dd1ca10496a64860e802b00a4011801501ba049468e90d706ba34dca6b94c2824b0d7469b91910236346c0d9812506ba34dc29380290046005406e80df0512348402f8085050a00bc30986e323ae15d43238d22824b153469580150236346c042811d050a00c4280831f1a6a04941908339067a34c46998d291a5e383c63e454d86ba34dc29380290046005406e80df0512348408d8d1b010a0a1428283ad297634740d9800d21c5149e1448d2106ba53fc69b435d8062046c08e811f002a00a401180dd17ca0a246908d350a1a450c06f805f1a36021414285a70bb634cc0dd90490dc20d74696854d29ed0d760dd844d091900561448d2100be046c68d8085050a00a406b839b0a4e0d7400a8d2b29fe34dc84683c3077a40fc69740158512348429380151a460e6c02f811b1a36021414283bf07720f046998d2d1a6e06ec22686150d5652b439c4a0b98fa08b4a7e4a0985a234921aec2891a42149c00a8d230236346c08f8a091a560efc1dc83c11a6611a46968d37037611342a0835d141528265048d2f0512348429380151a460e6c02f811b1a3602141428d0d1a6e0f0c1de903f9a6634b40dd94b3207d34360ef839b0236346c1428e510a0a192c8eb86a1037653ec69982e7077634b2504c527002a348c1cd80d70512348408d8d1b050a00a41d9908d076a34ac69b8d330a0a06ec8eb45278512)) (q (ReplayFast.packedGroup 6 0x50c4a88ab9025e12ec2358ac307da11d455685ad1c06495a293c5271e693506a0883e3097934f609a8414831f04d40c74d3b840644c269cc203235934de1db83e69a6b037424f909e9a6702747a582649a6315dc869855b0ac23d4a697c5ab0b5a2d9a685c5b119da169a26fc4db09be094a63ec11d054924de63e89371a790bb6a4082ec949710a4089937e933326642e38a1f1496348c6854a4b9a5e19bc3808a33149614dc9a6848b149934be50f92c9146534b614e82aa9a574a7c8984d2983fe4a7c9164d279d06386c0ad8ce09a4b04b48014d1b89921d5a68cc5ad2209342e295852f14911f0e0ff85ad0e4a1c8c7c386f51f5610343e1922c8917157424548a19a16346c4508d189a4707fc67e46438c861552450c4331141348624e83fb2211347e38a8d1d8de6141a450c8970a6214bc44f88771142224c8dd88909a37342c521899d1a3214c42978a5b14ba28d426485bb0432226c51181ff245a0a6c37786f90cea19cc15a81590555346625189309a1710bc21e889a9a07011418093eb014133f62d7935299d7080c378866b26a1335e0da81c6998f058c8364151853a45c20a6c4d502a2158c245877503c60154135814c998b14541124cbd893232be2be85dc80170ea40054c9d9a0a0ddc6814be3826638ca5c6cb8d17c627c263ec093126e385412e8e24808700e4021804519ad2f9617e8a9497c745b45c682f713c92e36911916c96275224589812f026a22d2589c901025a2ada587c3ab094e0c243f28442818f1a642fb8309018e01c2581cf6b06862bee1d8836894170e9c253848694130dd47ca49818666415c80688149293058c83d8fdf20d9182e305839f0f6920e60d6805303551fe611f92f28fef158493847f1a1e63f0a3ddc11503011e9e07b874d80a602da3a1c55f23491ba63748743198a08ac7404743845e08a466146e99cf233041168e768dc7014403e44eba6b213aa34fcceb0952339a332c4d30a5a13ea329c6150ca5190e11c82bc8c2b409c30a86430ca716e45874645892e0c6458546438afa190c2dc8497229e1fe457693a927b5190e321847508e615ac2d491a707922e3421a92ee8c8715f42b585b90b22125c72287f90fee2c0c21a93a91072130457d83c505ee4b742c146158b6e16e45894613825e4412307c031004204fa2f3c5e7130204b455845e7825e04c44a445e181220eec06e4011802236046ba82571af9153667e854d1b360594657454d82be056464e45279d320cc4685445989c24ca21d1c56707c508ee264823a86bb041c7b8435b9c5e331a188c29b1be50b5e09a910708290a262b685828493159427e421d8ad6487a103c66d25b505461b190a0829b02d407d86e9049d044607d80b481df16b47ab406f997a397c1158e52805b04549e0400f81de003a008c0111dea096c75c401184ba0964757400d81e242a2005c2e5229100162af90d2800700146908d4b1a32000c0068fd31a3e1d0ca6c40059a4e000c1408a088007003400180050022534486b4005822234940058c7d045a001469040118006002c088800d0212081c6968d1d00de34ac6a58d1918fa0534690802d0bea18747f7869f224e14040088150840f0ea41d39498829b52bc6a58d19001631f40ad81111a4a003406f814d261e348a0a6c00300de34aca5e8226800b04446928003001631f400294a08223000c006810729e634bc69b83a106b901be1d683ab293100160f082231a6a34e428a90691a55000e0378d21000a352c68c800d01be002c63e82251fa6347c1178d251a6a041c08185171a5e34740018d2a800b352c68c800b18fa00140ad94e0800b352c68c8111049204446a58d19037a34cc0378d21000a0534692949d001904460378d21000a003406f800b18fa016c7f8803d295d0016006800517ca021c04480851a4634b468d81e902f6093491d8fcb0ac211649d9900880df352c0058c7d22aa352c68c800d01be002c63e805b17c601bc2fa85fb297618e468e81b51a761a94042912480df044400680df001631f4037821d0002081a10ec00d1a9634640da8d1d21ae037c0058c7d29e201da103d4c11a4a352c68c800b23d231f20a6cd4b1a3200340818d1d036a037c0058c7d00b6479a088c00b141500b6694800b18fa00fc00680df001631f4002812500de435c103400d829a044469794fd001a34640de94c6801b0444697800d051234ac0168d2129fa538c0058c7d084634c46998527066a12947c6854d1a5a1adc8ad83ce829b0534691808f051234ac03480dd29fa0a2469581111a5e0f04a4d414d822234bc00694fd005a3484140800b18fa08b4a71805b010e1a6c2fc8d29024b00fc19894b482230b5c1448d2b076601a40058c7d29fa00b4690822d29c6049481b8d231a5200fc08886a90bf21914037814d043904461d182891a560ecc0888501063e0b841888d2d1a6e01a481b8d230a82003481d8358849306d468e4111862234b469b82891a560ecc03483a3024a40dc6918541005a34840ef800d29fa0a040058c7d045a001432086431fea1a9c12483e306e60d6c225817302210496a7e802d1a420a04a7183111a5a02240058c7d001a08b430a812487470a2434f8d2a86230a2469583b300d2002c63e94fd005a348411690371a4634d419c91270a0219046948fef007e17d430994cc801b) (ReplayFast.packedGroup 6 0x323c3d980d503ae05043aa87730ed61d9c54387768283008c00c81410fe51e763ce82d31b8d0fa61f484ae9b8f019c031802505aa33523cec2c700464cec3d98fca8d3f07ec11e4025803200943ce820c82b7019c0318dc702b61a7a6e3c06700ca38842548e1c8f3b0b1400c802521aa1e7264dcdd3193608ac6e3511d8b7244728b2c5b508e617628add35d1bd932a66558229195136660b2815f1b3132b63748cad02ce057470c8229195545561cf8308a29b112c1b451498aca42da8a1c56d0efd44e616480b30ace09f2899c2c90aca4e72061c0c300e1343e2dc8d0ea24b13248ce510780ca018c0118019103615360a2854ca20b1dbc032806306b51e9603380630f49440e264931ea1fb136c87cc5770a5143de1178ce8a1e7073c9c750e38b56496286ec5b70b722732834cb8322d6292282ac29f053a29e27fccff9056913e626c81e109f1406e1bb870e99df1ee4891937a982330448e74cd399a633ba6ded01b031606246de501b8006061c6b34f3da19617ac23a90549a8f05c48784cd399a606340c38d469e73173c25e4f2f8cbe3ab271cc3b919d9354e04e80029a873f2c0d34d139e5e3ce41918f3c8a37146c3714be3810602246a9445b88b60eec178410b8952042a20dc39d06ee0f3c80d80a287f30fe420d451d881a2c3a099c13317c638e46a1451ba2ce078428e85150a364fa228ecd1320d21472689c05122ce07846894e3986f638e2689cd13042114768b381e10a3a4fa286cc5311c651fd6267856d0fe9435e6ab84fca153015410850a185f24b9284ec56109c6092c2aa509b82be3a2a84bc0731cf200ec001506f8b5e47ba689c52d1a2521361de884ca0d344e428b8033044540ae042902a82170e74078810b20bd419619591e09f0b16d484b4f7d9f0a3df2711c05d00be388a82ec2030479415e1fd84269ab335640015049834e06c42388fcaa07f3e3c13b469b810e09fc34d5039820e0f9a450c8a114b1405e4e489cf08622712808cecd20724eea806d017046d402617e92830ead05460ff815086fb120487b837c9feb19f42d0912a9fe313246944feb825a070c3f8418f82e2063c9d884a726ca19a2363c6c70fa518b60e184330c593f8e7f58fe326662aca7f5c8a9116210bc4564fe3887a10cc54a4fe1a0062b9a7efc433085e21b27edc3cb0b113f1e2d491e29f8710c43e94fbd8aee434a7dbc52d23bd3ec626982489f5b259c09688ce9f2b0ccc1928ca0992305746484f8d9c8a050a7c2ceb119f1063e0b88135031d2a1e0b883ed150d23ee47d8636950f3edc9f648fb8c4209da2f3c5e711f604d44574969950e25a44534a87825a04bc5434f719ee24bb4097812d15753dc64818875026a22e27b2c12d0c2616644074f57853a4c927a9c29d03fe46aa7a5c13524c13cd62d685af13613cb67968b5908662382796c42f086e23ca0c7cfad031d25a67968969026221aa796c135025a234a790c3fb093a394687d90c5084d1e561fd849d27f6487472890c5085a1e542bb927c9a6312848a6498189b634c21d5c03f13010c3e1d5830e9e3f021ca104403805e100a77ac2c727493b361d290d89d730dd4a6a4d37820e34da757c39f29cd18562518614896b147ca69438b896a0e2a1afc46b06bd3a6626d8ecc9d0303849f84e798072505273bc159277d396e0c393b8906b11d441a4e5188da43f23d3c19f0f4d390e0cb87ba9c67157484e4e2f86464852682c2c5274d100e00e84029a03056497f4c71a3e6481256cc20f0422078ca0b4ad58b5216bc5624ad181ee4842565c0571f79115e7a88142833b04540ce845695871544876448989121b6c31945278a4e3a641968329064a3412293c52715860ccc1978d0895873c7c19a8d008a4f149c7904ab9867e4542556c5a90e452a7e17e8431220528262d4843107da1d0495b86d71412113a547c5b722ed29fe24e846d1c9649f487e4a2d8d8615ac2f792f0895b17b41e686e7234e4cc425649bb89ce14d245bc56b0b52469a3f3d29b269610923bfc77f0fce2b2c4dd8ad9087e22da4ddc77f1c5e2a7c89685f114fe26ec5688ad50b7616ac8c68e508eff1dfc9778ad892a3073c16f477f951e2544638847d058e1dfc89685f115a22b544dd85ab248e159c7c28a2c8eff22dc2d88a8f12a231c423e82c7153e39dc55c877f1c662ab23bfc7e715960f342d8847d058e1dfc35186e7066e12cc0b08b148eff1f9c565877f155b4164568480d8b762032547c7e7159639dc55c8a8f155a0f2c7218e5a951f39dc55c87e7159639e4373872b1d0212042ee8a7f151e3d0c56c88b7038612cc31683cd15862a7c24d85f10afd3a0673c86e70fce2b2c7e388b69cf339dc7218ab89cef424c638c7e715962ab41e58c711cb71b9c38984ad1ca712046f9c5dd0ad64bc2638c7e715962ab41e585ed1be616a456c912d07be31c2728c80d151d38ce17d92e1157138be3f38acb087a22da712c1a904c9385686084289be72c045684d9b88ee0b1c8994d8182e243e23f3c4970fcd35f62b390b69a9711dc7d8445187da1f4c228812726bd184e2d686128fd311dca3045078992141a3c1c5b30f051f9e3f487e71a96504425e90110bb9352e2398ab90b5a352c26183c51aeb50c42ee4d4b916e11ac23a92f908e611dc4a88ab9025e06fc2d68d4b0126496a6a5c47308ee))) (q (q (ReplayFast.packedGroup 6 0x2db454a942713bd090e2b380b304f507462f787dd0b0905d65798fbd0aee0d2c9978f5882e71e2c8d38b79078a11d485941239e5e1be2072c78b204e2de2031c06301ca2d7c5ad89dd267a07fc54940ef801e0374402895081cb018c69780e501de2d8c9b7812281df039403180ef05764be4697817503e2207c40e83530b621c9439d87410ffa381c38185ef1f6a1bac2b5856f0ada08fc22985dd16d2290c0b4817102e61204162896f089e0b041f583df16ca261499e83cb1fb612c477c8ee882eb03940318b6b25760fb44f3917b0f861dfa072c063057634bc5b38b8316e20d4c1f6882510461cec39292eb1eb619fc37d86af0bde05c40b98175090218c44ba85dd170215ac03381d10a86090c1208b7909a21bfc241837f1fb60bfc0728fe885772cd45988b2b03e22cb2077c0631a5e03bc5ab8b6116522d7c5aa8b5b07da1cec33f82f3057616e457442f3a7da2ba215dc4cb0ea23d542b582bb233503be03180ef16c62dac5b383530ffa15ac5b18b6b06a61774813932d07be2d941e5853d1e7507c61a982fd0699048e95f8b7481df34bc03180ef02460bcc0f8434da08e4cc467742f38e4a1c8c37a872d05fa1ee43ab8b8b0b1e17020f8cb8303e22e12160c00f197a11dc87980dc83e32dc41a983ed0e764bac39287230e823d6c33f86fb02d205c435786c10dd612044ba81d116f210c47e18e4706fe049c0df8093034d07460078827197a019c400823f03a20f8c07d88331491048e59a8b31165a2cdc1a982fd07da33bc88b856b0c9103be07782fd21c64afc5c340ef96e22e0c5c28b8106a643a421c88e880c7018c07787c70b62509426d845d2276169a077c57500c603bc5b08b5516ba16dc091878b16b211dc0bf41238b6e0d32077c2c100c61d8c0c182fd02d203bc0918fca81df438c5b98d0d01dd018e0f8859f06fa0bcca1285771f7a138403185610edf4f0c1264767a6862a4a179c7c705e615d629e85748c93409c5a04575a85e3a647b5898085e70bcc3b3434d801e20643c58751275a2d62179c2c103e214cc1a6876305e60df6178845b213d0d360f883eb0ede0bf4871917b171210e447541f183e2174c1a6837d09b63ef47b5857486fb1f1c1a6c1f10b9e174c1a684db0aee3ef47b59432869b1d9c0f882c10a661dc41a58f6b0ee60bf4739864905fa0d340b890e306f91dce6978b7107da517c7ac47718a661d8c179c2fd05e619268718b7285e70bf47398f250c9211343b8817105e50df64bb847707be2dec1e58f2a85e70bf48718b8912ee11dc5048b7a83e307c47b5837d25ee0da417987c70aeb16c42bb943286fb07c47b5834b1a5e0df45ab8b6116aa1dcc2db857516b91dce1f6878b1eb21d445ac84810af635023a8c78b204e2d621bec1f11ed60df42bac53d285d0df60f8875105820fb41a58d2f0ede0bf437f90e316f61d047ac86b106f90d363b8842483e307c427087c703e213843b384e1069a1d42270c4db0aee156a1a6cd2f0a661dbc160853f07da0bf477e86491ce63c941a687710576176c2ad8f33098e13841438fdd1d623c8c281857527e51dc659b8b330b6e2a7c24b8b2e8edf003c4138b67170a2e042db878b28ba2de23b3cb61275e2d723b1cb85275e2e022bad2bd0ae91d465b88b6316e64dbc87142c196da4ebc5b441f1847207c416085b127fa15847de875116ae2ca46a38a928ea334bc3a88b710ec62d8a3a8cd2f0ea21d8c5958d4715291d8e17e873b21c619fc599908315391d465988d4715350b060f882391a5e0b043a8824d03de1dbc3b387628edf4b3c2e68fbc8ecf093427181ef0a661d9c2a985cd0b4d1d9e2ed854f181631bc2268c788ea334bc16082c50ea11d8e5b88b6316e61d6e17e90e285832d5c594817105811d462b080690b3a154c2bb857b0a6631bc631837906ea2fcc63980fb07c507c60f885cd0ac24ff2324cf311e4a113473941f18ea209340f881ef0bb615dc2a785b10c911d4611c8d2f04961d442d885d925fa259c4a1907121051d467c9859d0aa6176c2bb86498a6631bc6058c7918c611345b8936f16c50a861f6829d0b6e0a822a6c0bd00aa122a2a2c5c7284a14da249d1271c950c4629d84f6861f2db49b98b8485b711ac0adc00f0f824eb40ad421d88d646220e0c49d20ad056e24985dc8283125ca1240db8472087206ac46d0f2901a62b085d880cf17742b582bd0b2e1512032c7a7033e04fc0a181190cf9018e26d8561272e156a02ccc9d1915003e64791eb001d00961938ee080470b8c180400f801e1ef43cf875b10361ecc3d587b10b8616e43d14019858e1922007c14110561d8c007806500c6008c00c82b90a99003e3b1883702821fbc012877d1ec61cac335800f0f8a4b6c3ea400f8ec620dc0a087ef004a1df421f85b90ea2036c06a83e7001e205c8a88066801f3d8c39986eb0e6217bc21f883700d2018c02c923325e20f2c7238481075e455c0e0815b001e08b410c9001061e3422033c79306221f52012c4730b6a05040338063057200943d28ebd23b60b6c882476382821dba3aace532465050615c81408e5310fc9774141a20e323c0a0877d10361d8c3b9878508624a3c3aa847d08e21dc43bb83ed0ece3d0c95a872b0e52131c35f8675241e4c0417e918b0f0214b48fc4141903605023b5c22917a105068a784810f3a) (ReplayFast.packedGroup 6 0x41fa0b5c08502d52b2e2d58722839b03a40e64a9f808a4292305c32b0c15282e0db8a0a801b06dc0064a9b836e53a2545c5af25452a0e1cf9090839306dc0e440178112005a524c24326fa4c82478c2fb05f223c241bc031063620da522c31907e6292c88849e79ef251ca4f2c1d308ee434408a940284df09bc89b49e3892e0b4c26149e1a7da2a2a4a8c951086210fc46049dd94f210c453a44b3838612ca4bbc3b5076e17724bac57f204d026e8668221013525ce2dc85b71641259e2dc92a092a3231421c8b0490170fb440548e5a4fa0d1a436cb1b08622c223e2cd4d0f8920fe018883787fa4dfa419c05700690e0698b83808fab1f5413a482b826a46c2413c29b1b59209607b82789047159c7c2481f81f64a3240ec5b30ac63d1a40dc4770ae920660b480932805205e0a180029013125c41a80dc900b16e414d813108724732400c2c90f051ff690f90890ff715ec1b447d38fa641ca3f9c49d218d1fbe23b8fa28fbb04c488044c187a613023ead28d04f1135e26b8f7c8fa7146c1a347c5921610c447f47c388d6176205cc01d01711f0699a90c529051ef61638eaa8f73267c4d947b3839e06aa248c2c504f50d9e13a90a904f10d9600e80af20910d7e248846106be1e5c1b2836724fd1e7e2be80dc89bb0ff426e477783e64ab23a8c1d3235e1d443f446518b56467a2a4c6512455098e26586830d0a1bb40d4870309da098c1bc8548854f16d43fd41d1824e44420c8c19108a9018e3d981d10f7216ac03188a90536172c33982a703fe21fa031c0630f6607443dc87770f3e3d442d5873b0b9619fc33993ed238a51523cfc79f15051ee64748d25153507463bb81d112e91ece3bb8af10b56255445e8a7115b604b48c347b182e22b6a3d5c3d504e51e9637786fb26b51e8e2af8f848f3f3eb4801479d8796469a3ccc4a101b91e5670c8cc08f2711348084109821203723c2c7850f260ddc1ba8d828f273c241bd8d8480b3016441f837506f632323c2cd871e220de47854781810203723bec4a1195d1dde97080628a8b0ae416f44999f96500a1b1c4990a890bfe1b182fe84870b24121477385764a723b8c0f901750fe691e87d2801f003c1fc4767801e4c2a3b1c00f15951d460078d9a8dcf003c69a45e1801e178226ec00f09b919260078ff6802b003c00a4643801e43fa2e1c00f1009152e00793a88a8b003c9c643d1801e0f42268c00f22c110b6007903687ab003c870434d801e3dfa187c00f2085037600780dc85af003c1ea4035801e00d2160c7050df90aee09a812f115105ce17e88e082b7127415d406380c60b042378f2102b6018c160846f0b22097c0b98d2f05ae1cec33f86fb27f64f1c6b4856b069605a49bd88210efd0b5e0b98d2f14922e0c11f85cb0cbe279498281fb15350b061a68063093a0b04470876715d10b060ad82c10b910aee16382ba8583056c160864307be05cc03182cb05a60aec0a182d70a8a37042688aee85af0bf416b82fd02a2120c54c42d7935a0b5c49042bb87f61774238911905764f1a160c6431a5e2d6c5bc83cb1ae90aee923900f0a9649f42164019801e1e5c00a801882b705cc03185c30576056c24e846f058218fc18742c188de167c88484610bba0b045c5430f949e11bc1fd8d2108c22e2c1a5823f1c0d0b062b5830e82b70b04031815b05750c3e1a587fc85770aec32183df0c922d841878b7f079614f479546498c86170c0318d2f0c9210c47a0849d257e438c92f942516f5192639191770dda163c2dc875715d10b0669782c08c870b6c031462d801e32f406e45c396ce2e1454d879b11d116462b3927089070bf488a82f38dce1c4c3aa415b88de056a0bac2fd153e163c2c8879909d1039626d93a280c7018c69780e502ea2cac5b388e3152a2d8c179905d14850bce2d882c50ace35447a3896f1fd62d9212fc2c708fa4f2a0c7c5770c8505d60c78d2f00c6039412f82f302ea2a5c52288e5053a04c410182ab0cde1bd40d4913116e62784928922d260a2dd4263823908a7157c949417587da34bc03180e5031e097c179808108a616140ba84828b0b11d42bac00f28b9114e163847d27964ddc229829f09a21d042e586c50ce615d498e9297112d15d650f916b0efd134654c89e3238e2df2229ca7115de38f445e42f396e223a417989750c5a2de423a800f104e5172179c2c705e62bc21bec1a926090bce14f847d279641a212fcb31147e2a0c9548b350abe233c9548b350262080c17982ad1a562744263866f16660a3c0d4857704be08e42aa42f39a5227420c7c0e50b62018c6a8837d05e616c46a88567058a3d1c1f684831a5e05d60ba845314e2063c5774483928625cc7ef886d02623462229c3ed0c2605d445e437d8b6235444b38a831b5a0a6c56d434d96ce2a5469189de85ff157c7de42f3952e3d2c4b8417582e241d2091c123231d05ce5988a831a462742072c2bb01ca05cc5508d2313d105ce697806301ca05cc0ba8a971a462782160ce170e7907464908d23128505d62e586730e4a1bd40ba9175146629c41018ea327b210346964175a2ea29c40ba8af726cd05d62b382c50e4a0fb416085b702ea2bd4813856b03a10b062e188bc82e72cdc0b985b915b505ce00788090f162cbc23a945c81cb018c6978b8501ca16e457840e582e615ac07242bb96ce)) (q (ReplayFast.packedGroup 6 0x3af20f6c1ed0aa92bb6a40885e90df0b1c8ac441b81ce106a427c2a325ca15ac42745e78bce21ba56fc5db08b6154a56dc0b909311de60e98477058e1de253ed04521ad12660e9847713ca1262464c9b50f1626c204dc09b25c223248ba895125dd258e238895b8aca16cc7c9493387f612743f393fa9193026c3e1c47727011ec623b947d0ae91c5e3be80dc8e0f0b245b8409b891623242d4917515b61c1c53a8adf138a1c8c8b792ef1f56164c3d892e30a5a026c51a470792662bb44d48a730efe2bb43838a1d051e4de438b47078b660b142b287c314ee0d4c7d8870714f924ce2d48963127e255c48f895b12661c8c8b781fb2561256e2d982c50aca1f0c4ad83531f621c1c4b04adba2ea23242de85a91c4a2c1457c83cb234e21b4977856b15b62bda712ce2522ea2bb49b58a789c4b45d49b5895c9a5b10c43aa4aed826a3f1a56fd30d22dd287e09a9361109123269778e45143e45d43328adf087e4ebc4644ae981fe09f256fc5a915da406250fcae9143e159472292ef22ea2b7c16285bd0b5238941e58d2c9c4b0b142de85a915de0f24696d11f051609f413a885727c2477466e4a939c4a19ba50fce4525de287c14585a9152610ec8ba8d2d223d2a4e72283df15d24bbc50f877105162a4c75a8a3915fa257457781fb079202746b84eb58b721704395866b25b63ad2549ca9314f22bac88e4aed8b6e16e458d4a1f95d2391450f92ef15da3ad675a843b22ea28ca75ad17514712bb672283df051e07ec75a8aed087645d46964aed95da45d45774aed87923c1250fc5a925de2a4c575911f051e287c21d8a2695d70f2497d8a9895d339149779175139210ec4e049558aca09f23d8c2db0f6245d457c843515d11ec62d48f0b22ea16fc5768aeb12aa0fb43d892ea9e1716a41e48f09a6f2469a783c5a922ee17b42dc8a7305e629e2782d17515f92a4e553843b15253aae755910a9e070ffc9c94c7189aa31c487c4efda1ba45ba638c5131ed6442a28cc1bd18e1143628685190e120d140314ef99426223c2198a0287a30f441cc4cf98a1e33e2774c4db0aee148a772d0531c1e0e421eec04f07b9344e68980629d6f15dc90f4eaba8fa39ca753d0531f3e09e2751c90906a623e25accb59084939d61e588809343266c97889a08f4b1e948c74e738af60372737c6bf05e50b0e14f82c29c432d2c7108b4c84df01541374e4b8ada392a729c56d1639392e1a9925490db21b49774351853e0d42436c86d22dd38f626d85771302148a18bc1fd1b810c4e1898316858318c4160934c9c434704952934c801f444c0074e198aba088c6a084f887bb3fcc1ee8f7697c710f45f144eb899213aa3b9c3c90ee5381e2d5905a8ff71fec2ac4e038f3241026ffc3ff1f51353e6a7940f000537ee1a4831507c9238647988e0871f49dc0298111016a0e3c06b92629b8b35646e2458f8b1e3702436c5b70b7221b2474c2fd246a1d5a0b9c8e302e623a21eec3dd098931e65d98c791685344e6898dfb1e560ca47914dfb865e0c9479b4df9a8f609d26a3cf3f1a8d371e75893d09b8316ac93c4db98af64d8a6dbc1bd1cdd36d635f87ec862f0c5c26d91529b530eec2ee4da584e609f42b094e49a6b14f469a4d9ba05e40e269ace171e3134b669a8ae89a13408c2134cff917e086447b4cf59a5a33fa679cd0919e60ccc19a8f0299e733d41978cf29a13342467b44bf898a12fc08383b507c50dbe927803106dd363e04e82649b0b3e2c52543b7a04e0edc4ba4c7f866631fa6c1c21910e535a66688c7f064e353c0018d690312369226ed24d09ba00d26a2d1271a8a442a6bfcdb51bf60c9c6ff48299052328a6bace03292e37e26b4cdb7064e36e264bcc9704523262605c3311815353620b85d309f9351e5b083cb16fd238647083cb11cd23ce1e683c911e535069f08cc5243d34d61e58aee86570cac6704d2f8a4e018a672ced702be386a671cce5064a338a696cd2d19ce0ccc7704d2d866a0cbc671432b9da20cac76a4d299a5246cc66d822d1d6d34a676590f71d4d347e68f822d22b5347e6ef81571c3d34367b4902c9a133c147834cff99d23b8c1988eec84b73a946bb825b1d8d33be67f8ce8804b00946774cff9dc60c9c7734cef99ce338c1918ce4804b0094198832b1dbd00960128ee4993b3c5c67f83311e19323e67f8f1706563c3a646c06d092531e611f8a5e98170c9c73a44938792124a5f1c3cd24e92e468c9933120cd2e2668f92f0970f1324804449385ee04bc19b905108290dc624993c6801f47ec6d484790ac635fc93b8055001e51dc05a80d701f60dc47d04b8586ea0dec6c74b83a2ea16fa5c0d427202d2df68ba85bd25de2df44ee8d23202d2b7e574843b15f92b7656f8ae315ca05d456e4b7da5562c1a5bcc4fd0b4210625bac59508252dc62d9856527092dae047808b04f52d9e42b8ce096bf11bc7904b5b8dda4d125acd24108552d5e9e3927d1c952d062b191dd28352cd60ff92949667134c3e84b318a5a026a595cb9107962e92594c07f10ae1f2c9a74a53879a294a57ac34b0fe51dce1e68b9885770aec3b9894295e702a406e4a9f81c22a7a26bc4d309ad17a62d785e88f670b1c3d94175886205d2578c2c521e52a6e1d08a9a950703c454141c981e2072256dc52d2635100e0188402810b02145f143f787ee) (ReplayFast.packedGroup 6 0x36aa537cd4f1a2e0c946684a258aca122c9d34825858a0b5441240b18aca007c10580b109163412508c56509b2082427e4825904a1f52504c46f0b2127d62b691a693bb16c46a840bb914623e40a18f710176354c43a49d9899e43d21fac3f50b6a4b1496f431b8aee43f48a0942509c20c6c9ea474389aa1d0a4d0d17d2655267e2d789b692d311f482c49678b5a16bc55a4933826a280a478c1ff289923260ff933c905f165432847b98f72267c0fe8a249053000c6ac825d1bc5206644082fd11051c26384887703fe22423f7c66f0cd206a433f8265103220823e9c17115891f3e0b888208f5735fc4144781a51244c21fbc60f07ed1dd621b8e368ed30bec1e693868e13080c9ab45338a661c22131c23f04c65112011d45300451b9e047808b04f115e6080839885e3510c2ac857905e1166e99e877e86c30d842cd455f87e6380a1b0c1cf0abe3d741b080dc8b3702042cd460d893e2c8a2cdc55f1eba1dd2296c5e125e9009e373858f0a4a16f4273859b0f9e009a0e8c47d0ace3d747b080b3226a500c08a8fcb0e86176c88440ab8c1a3fb489c40278b1e149423e82c70b7a139c05581cf0ed20ae401385d918b203743be8534804f16f42c780ab0572139c10782c70a4a11f43b481cf0b3617342af87ab05aa037412884a109361df43c0897726c6009c29a81d1044a43743f78efb1dfe39a478b8f1b1c461f4c417852c8f03403c08e8780905f20bc6db8e0a905f06e40dd8e30815716f42c782c70156151214bc49f195d02ae2c7852501560a5c0838fc48157163c29282c7052e3e940559213022a3f2c08380ff205e157c16884e7093a0fec9fd84250afe144c18c8c9d00c51fbe9e3877d1f9644ec6ff47818efa37fa3bac77501560d843c0477588fa0b1c3ba92128fa750d43e98f4f0efd1f4ea1a81fd11911f3e163847d0ed20ae469a8567016611f41e847b3a32a49da3d5c5bd126250d45ad4775a80604543ba8fca8b37163c1b1859a87a7125c8d78797106a0f4c06e436383a646bc3f4821d06c51de681190c9035516fe3bc8adb1f95164e107801486c3157c73983608b1f1b9c8ba858f0b2616f45c092ee8b1f163c2c9c5bf0a4a11d42b391a30b251b9e84985248b7f166c2df943509ce509c64992d112364a444ce45bf8b36163e8ba858e8b3702042c9c5850a49163e4ee92ee8afb0b147a4912e8af71a3482f45718ad608e48a0452d84fe3f62292c01503e6163a209c2fd082511865598f51157905ce478817288a710b43d5439b9e06403a1b2d0c921f505ae116816a8523136c22940ef858a03ba138c52d0fa5098e101826282eb0b241b2406580a601920b5c39f20c900660c28968802b05ac0ba852508c20a5416a80150aee15f42c94015813605ac163817508c20b542de8525002a09c416885db02520064436401585a20a542ed818508960a440a78593002a1e7c1cd85351e363a6c78b856f836e12a424481c888c314940ba816b058e472c2b785770afa03745ab84608adf026c2de8535044a15bc2de82b88a4b05ac0ba93fb0a4a0b542b884610bba15ec9b18593858e0374046808b0baa492a2bdc5610b36508c2e14571813605ac163817527f6149416a827105a216f429a8c590ae221b2138c47b216e09c417ac2f5035915c624c82710fdd15bea098efc8a4b05ac0ba93fb058e472c2308523a6c60372230c2c7039e3bd405485d30baa0bd641781b0852311c42b08ef523461b9a0bac09b02d616f40ba829105ea15a415385db08c2148c8b792ef0b72405a230c49904021e5a17ac1750b7a15dc15c82f4852305d404d816b0b7a11c4148856910de167c2ce85db08c249f41de836b0afe00cc1108525126614f2148c09b02d611c40ba856b0b7a15ec2bb85db0f02504414882b903a10a4686e8ebd137e17048b9872b0e62049c34085ef0f6626840b48ceb057e27620bac09b02d64fec1488569054e409c2ee848102ea3ad4291c569054e45bc2dc8add1c4a3c1a148d3fb013616f42ee82b905220bd604d85bd03a23bf2148c4db1c7a148ca1493d283a3089429a81d11f9e504a100c0fb22361de40fbc01d1f95074629a8af682eb05d4a1389bf1e1a4d544fa41758efe05d496589b3136a26bc50489b082d716f42df816b1e1626fc8ba92ef101e074480b416b8b7e2844a1385bf142216a44b3877f22ea29e45378a73127e1f3c1e591a7223e163c9a4916f0b9615c42b78291040207dc17a85930d1205ac15f49679a6616f404d8cdd213a08848b78ee912cd3c1e7838b5ba2de16e44ee4a11813645d49778b19087e231a2dfc09b14223ad478c8e450b5245d439185bf13862d6c4e24f19a2de050486e4a119422509c5088f190efe39148b785b914e64cfc53a4f198b7a409c699809b19b9284604d8a111c8a3c165b89175053a257c6d68b0699bb0b142b085770af604a429a822501ba170c66e80f504f93af69d789b882eb289c5108175144534ce6998ebd1e0a50d4786d175132d3af675e8f0ba2ea26a275ecd331d7a07f42c74f05a84e34ca75ec5a9262a28724dfc29b053a26fa699c09b0b5245bc2dc8aff1396257c51d9409051e34ca75ad175139538968ba940904792dc68ba8ae492e725cc8b74a11a2de16e453d435fa35e11dc1af80dc93eb28444fa817514012be6989877e8b1f163c8b74af7844a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec34d817b079e160476382e106e6213476e400781ee3a0c0db80f91d9201840838ed507422f0c06f8c2d015a0f3c2c083731dba0a34763869b000e40040bd428d90be2132003c0f71d0603d46708bc3000e300a0bdcbc3020e3b541d08308815b03dc7418061020e3b541d08bc30d6e1acc80080ad244a0032056c0f91d92035c616828304fe3b747638551015a217c1b540ad81f23b2413f8ec705063b7407a8ce1020e02b476a4001820e3b5476c83a1000205ec76982eb051a35dc07a80f919c23b24141827f01a23b7476386b7109a17e4056c0ad15863b3c66a8124851b3b64000817b1da6041c76a83a1051a181430485f90d760344764810301fe1a94670428d9db200040bd8ed305d6034c1468ce101fe03f47648e83050609fc76e8ec7109a15441b98f9923ee47fc2378ea51baa50640f18832851b05ec76981071daa0e841468ec9020630aa146c2eb17860a0c13f80d11dba3b1c35b884d0bf20dcc73c828d0e1d30ae0bd8ed30196041c76a83a11786037c35285f50bfe1b6c35d93fe8d4b3a0c01c8bc3180505ee0838ed507422f0c0bd86b70d6a17e434986a70c061a9476480f9020603fc6bb8e8319c200e4601c8151dad1a960838ed5050609fc3528d771d9e486c840844b089a06140bf8e5c8d4b03d46708bc3020e3b54767803f06ea04941728eb9060608bc3d2417b9786041c76a80df079e0dd47674001820e3b5476c83a100ba35dc07a80f901ee3384764800101a23b4c6538ece8003338474181071daa2f0c06f81c5000103465e181071daa037c1e7837301a1000602d86b70d6617e4006800100e103467b581071daa30b42c08edd100e4c8a02ec1071daa3b641d08bc301be020c0bd8e1b00ba06f4068417b820e3b5476c83a11786037c06b80d30d4a3a0c07e94d719c2016c01c841b1da60bac601902b1cba05ec3bd8d8882f7046c67080391786041c76a80df01a633546158e810bee180c3bd817a9857046c61684211dae1d8c0b28dd498072f0c0838ed501be2f1e3598b35879e1dee1bd8ece8837338401c8ec9020e3b541d08bc306ee106c6c4825504b233548af8ec68d4b3b640db8083020e3b541d08bc301be1dec068c6a501a21acc22583cf06e60ddc59a477b837e041c76b84c30ef6058c54a4bc3820e3b5476b8bbd865e3b3a5d8c5811db92dd66ea83d91da52cd67b58ed2964b06347f2920695af041c2c08ed490b70ccc767441f88463b421ecc1850312397408a920a820f041c61591a8875f2b0c76341c582ce3b5a083ced71d9e041c76482830202338402d80fb1aee00e404181051d06037c19988150bea071476c83af036e1a920e2c0df020203ec6bb81051d063b3c6708039066620542fd863902ce0f6472e8189036607121ecc5f70c0617d476781071d920a0c0808ce100b603ec6bb80390106041474180df07b21a940da8e1b023605ec1bc94a31da505ee050818502f50f6606f8107020203ec6bb81051d062b5c2fb860301a630b41d683a91da23b4c175885b294e0dcc1ec91ff224e375420f8e990a1e41143b14ad78bfa199c76482831d4a097466a829295973a0c6708d2702c22a568118dd489f313e41104a938b561cea4b7cc030bb1152614781fd0a91048e14781fd024506be0d7823921dd126e690849b093a2bda057c0af04f90aee15d88e312de04b454a4a6b924a26c40968882943311f42d9863e932316b4943491795ae16bc3368a1913222b5c59291c5122d286656b8a6b143215942d982c5164a0a9c9c2896317622f0c5de9337122d28665e38acb1f562b5c5928b35143113b614792db03f62a4a155c2ab250a19c427686c516e929ae5358ad70b5e2c943918fab25b628623f7c29d03f64b8c14787ee843b074c10e4e378b66169a718c51522cd2a5e5b18a97026a25c2715c0e30389259e2d589669b8b16dc8819298905320a46e24e29803e501a043c0872131369e1628da69b1b3afc780825d1b19389ea068a6928164b345174a69942e502c5344e258b52382a711c2c712d316cc4b44e0b8b964abc8b74e039f0640525a0c1f31681378e14d82191ff24b6a6dec12d03864eaa6c0c28f043250f496d4d3f851e322232dc1ff260a196c7d586ed25c6165c9164c8983f63ab432e93a0981336040b88c08990b320c644822919092c3610582090069254669f8951161a10cc58f4c7d83ca31f203bc0e900ed36de1bd89bb864626ea6d5c5a709e648a24ddc6050d2640041718747060614044dd4d9393964cdc50341b1836206b408a93de9b072ef458b8219141929262d5933d0e4a07cc3818a488ae326842b88f4c8da7132c7a286d30dda13a26bfc8a3047e237a6aed34d2876470a6acc8b9159a10cc55d4d539aa610fc21c89fa9aab3f4c04b4d53910610c44434d3f92a2233269ac41f1f0134ce6539375243534161bd8f6d0e8d340626b912a996741148a54ca7873a0dd439f4c95807e01c4a2780e91d110e4e0b2839302be365a648ccb31b2632446808163194d32466c98c911929337666e8e291c5634fc90b8e2699bb05747498d5d1d1e485c7484cad995a34a265fcd8310d1131603f8e0f01fa1312657d05315d201fa529c3c914a51cde39b91789817512c45143c38786412a5c0c4b903ad2c8e5088a2495ef15fc2ee4adb9b7a2b6c7244add981632fa56dcdbd1aaa) (q (ReplayFast.packedGroup 6 0x9dc72e40d1865a032e17383a50f6a3a02003c00719c23b5c67281651529001e0038ed5007202b619f8eda8107050c09f8119082d001e0419053000d02860299020800f020c0038e83014237547ea8053033e1e9c00080ad1eea15f40eb40ad99ca3382051c3770f25020e0418ece8143028c67040838002020c190833100fe3382041c083000e0b547414083810633847648d7701420dec30286a90e1e47dc2c0825504b23a9476e8ec703c62b0c1278ed30a7e5352050cce1200217e473c8cd50146375402b80a11d5e3b4467284211c1102866ea811319c9020e6bb80831db50036006868e8107000403f833d1dae485c76840078002071467080071c3605547ce8dd480ef0dec6814007800e37540b18ed68073000403f4007838a338403c80018072001c6bb80f51596001c6bb80f519c203e476480a11db200e474181b7020e3b542548bc301be020c763800104d633548188076810706dc25483a127ee3c7a000c0ad0001001e0508ed900723a0c0838ed509520e845e180df01060f3c35c86390392032c6ea80391d06001c0c28189075d032e0838ed501423b6401c8e8309520e845e180df031a085476740398002035c1ea81031aee3b240688038815b07bc12640398072181406b83d51aee041c76a90bd1d9d00e601c8dd501ae0f546bb80fd19c22f0c2fc8e810147059476b403981ae0f546bb80fd19c200e400085a51786041c76a80d3185a045c05680a303ca1d8c1708211041a139c12a8ecf06f642f49f583028147035c1ea8d7701fa338401c81031d92041c76a8bc301be33547528e7904ba17dc301877b014502b60818ec901ae0f546bb80fd19c22f0c0838ed500ae33547528ecf1cf2097402ed01d2179001e05080010b4a041c76a844b000e017472e84630ba6175c23780ad1aee06240c58e831baa03f40818ec90196015c66a8ea504fa3b3c12e837b1335032e000844b000e017472e80ad1aee062c6ea8117014247c483540ad81420004225805d23e23974003818501ee3a0c0c38dd5022e051a02ec007030a521c0004007820e3b540508ed9000e05ec741810301fa042c6bb80a11db20f64065805d08363b440568ed287b3037c0838ed51786028476c83a1021635dc0bd8e8301fa33840818ec9090e00e436f86dd0bf2180c73c828f013d08561bd9369210105ee0508ed9020e3b540e480a11db206dc0838ed509520e84244410b820e3b540508ed9074203dc2b78e8281a31694616825504b2042a050c1071daa3b3c0bd80a119c2513c2fa86970c3a3abc768842301a2386a0a4ce430896117c90d8ed2814305ec7678bc3020e3b5406f80f501fa02846bb8e831da2108c76b8e1b095606d45928dd5009e052430286070c421b3431c82770886335c72e8405030a3a820a4c1071daa42040c28189029239720bdc17b01fa3a0c0508ed108463b5c0ae8e1a81433b3c07a8d77008a041c76a837b1d5e1a643538603014105ee000817b023a403a0bdcecf020e3b54670817b1da23abc34c8603007e0b8c30580d71a4e0f546bb837b042905ee2118ce482174ff476340d1800209dc89e8e5c819b12ac0b39031102900067678ed702f633840008d7701ee3a0c0b381071daa12ac07c8ec91786042c64a85fb0bfe18e435d8ca71da603440669200800305ec6708ed70002041c76a8ecf07b2339490b841e87b33b3c2bd80d301ae0f6474184d11d9205ec6708bc3020e3b5474091810bea095412e82590d1a3a94763858121da3b7429f85511d723b4a2bdc0d301ae0f6474184d11d92041c76a8bb106e600040838ed506ee3b4c22d8c2d108d0f66767817b19c23b5c01c8bc3102a17fc35d85f70c06041c76a84ab00020dec8408ca723fe2dd20bdced700022f0c0838ed501be03d407e8d771d0612ac767837b02f606140c681891baa39741ec87bb051b3b4c225839d0af6486a0bdc0f51aee041c76a8ecf06f605ec7688ed701fa3a0c25580011786037c84086070c1218e435d83cf019a41ec0ae84231c3505ee76b828d1d9d028607a8d7701fa3a0c8ff8dd501be02840bd81850312112c1d7c7bb1cb90a3607e8e8301ea35dc0838ed506f6399c541421581a6035c2688ec9051e1c3a0bdc0df23fe02847668b74821703d46708ed11786037c01f80710bea041c76a800d8d2e3aba000c1071daa3b640008007894a3b5a000ced900023b440038d77001a3a0c07e8103015a106c76940ad81fa338401c81031d9202b40838ed507422f0c06f8083079e362435a8cd50c061c3c12a8259075d020e083877b1da900360418061020e3b541d08bc301be042c0068bc6821702b40838ed507422f0c0858ce101fe3b2413f8ec702f61adc35a90010c0608549dd8ed2842b041c76a877b23ee3a940f1821482f72f0c0838ed501be30b41e7837306ee0a34769410b820e3b541d08bc301be042c35b8b34821700e45e185f9180502b676e8ad71d9203fc0818061015a041c76a83a11786037c2b98d051d9d02b667080391d06020c0838ed5178600342fa8c02800f00047688ed9020e3b5407c8ec9000e2ec476982e701ee3a0c07c8ec901ea338403081071daa3b645e1856b1d9e0e8401f8ca706ea362435b86b5021608bc34986a704fe0c0c3d28eb8800f03dc74181b701f23b2403081071daa0e845e180df000e17d42ff85f90d2e) (ReplayFast.packedGroup 6 0x1f246bb874b06f20fc2005c0091da63b1c2a08ecf00023b2476d833f1ff63a9412386590d5640ec00540f3805a3b3a05fc0c11aee3b5c76a8ed900123b4c0118dd501e63b447678375017e0dd49cc40f38002022c1df80dc8183008c6ea818d0025003690186250d42423a004cecf01e6061400682eb0772040c0048e5d038a3b640dd80231baa043c0a38d771dae001c83686170c3a189c73b81771c36112c1b483871daa252406040f3828e35dc081804d038a3b640048e5d1dae008c6ea8007000202dc1c38ed51d9e0cbc252840d0886008c6ea810f000e1b2c36486190c3a41b473b818701e500360a38d770206013476b80231baa00047688107016e0dcc1c38ed5001a3b3a083c1c51db23b5c76880231baa002472e810f000e061408a4103838a3b640a38d771dae0d2c670810703ca03ac76a8ec9070e07241378ed1065a008c6ea8007002a3b3c2068103277903ce70d80c19f9a3a0a01ccedb067a00e2006c00d27310026048800100123b641dd80dc817f1a4c35b8a828013052476a81471aee3b5c05f80c103323a0c76780f1094a001c0db81c70c6e1b3430d863301220d2c0118dd500020cbc663800903360372060c0bf028e35dc1a581491daa079476b84a50902008c6ea90cb07123b3c8e9840d097a260a05fc1471aee0d2c0a48ed503ca3b5c25283a100463754003818521960dcc7678049081a0cbc05f83cf0d6e1a4c36683050b1e112205fc1491daa3b5c0a38d77030a0d2c0f290cb1d9e0cbc0118dd500920dcc2f584a5074205a400380c1017e03c40798e831d92046c1348ffd1c363b1c75281dd0a320fbc0c841e599c203b40834147828e3a0c0118dd5031a052400941478696051c0f28ed9038b00042f04147828e071419d8038838b051c1dc80231baa00040e28012828f3b440a381bd9dae008c6ea80071d9e4444a424147815a051a0c5ce771f1e4ef20a3ced11dae008c6ea80071daa004c0c2818b1cba046c70d8e151db212941cf81bd028d046e9db8f7b0236507425e41e599c2038408341c981ea5192083ced71da6008c6ea8ce10076001c0838ed5066a129403885fb0d9e44fc767419b8db61a5c1d084a51da6001c1dc83bd1da23b74a58850322aa111c2b985c1090a0ba48158fb2820f3b5c67080010762066c1f283b10046375401d800700020dcc1c38d771d9e0ccc08381c583161d9c72e419f881a238a0cdcce109463b5c0118dd50076001c7678333081a2f3203bd46700e1004e76a8ecf00260cbc76b40139daa3b3c00380231baa3b5c84086050c36039c206906d002601da0cbc1b5004637540c68007240e188431b8e2a8303481c70d4149800219220a3c10d23d90456767810ba77a4c9c836402da89e40a46534023805a3e3401140f586723b6a066c03f102902861998ed680f30cb476b402d8ea2008e00380a106420334767802d0046061407a8373070e35dc0228079020f3a0407090a281eb0334083802c804700b4066800100460e1c3a64023819a02840118079815a3382011cd770046045472e80a10642001c74085f50c3a044c0a34023819a00b41d880a10046355c1908d77000e00041f28373230210b412d402d9dae3b6c000802d00f2338476980cd01420c8400383391da203d40668ecf000200b403c8ce10116042c0c2819f1d060eac76c83b501b9042e02980231eea00b676980cd01420c8400380011c363b6c19c833f1dae3b44670810b01964eec6bb869d0e9a188c1b9827720223974225802c82173b3c01f80a10642001c0c28a9f1aee067c0cd8e831cba41f440a40f5819635da066c0cd1d9d037e34b861d0612004c80540cd9dae3b540508321000e00040668ed9094a0e8406f8e8301ea386c03c8ce1289e0eac2ff81850d76042c39f40f58742129454d80f1000e1b8434586b90c760f3c0e28cd681bf000406f8e5d032e075a06fced501be386c050800704ee05ec3118ed10bf6513c0f28ce081bf000403c81d701ea3382066c0cd1d063fcc00080a1019a3a0c0c08e1b1daa001c670944f0bea1874346814901bd03360508001019a386c0c0c079258d033676a8ed7095603c405083210392042c0668e5d022a482c1468180819b3b5405080cd19c2001c0bd8ed103cb0cf476d41c9836a3b5476b8007030a41ec31a8603210235dc0cd88fb1cb903360da8ed51dae03c40508321007e03320e2c185021505ee81f8eae821700041b9837b0e9a35da07ac007030a067c8538d768143008c2e48e171dad008e0508ce102163b5476b80231c362ef420280071d9e3d44a2785f50c3a03d425581c481eb001c9fa944e814303d400093b480473b5c0858ed5177a3b5c0858ed500463b4407a800708463b6425288e680473b5c0858ed5080a0ca40e4817b09563a0c050802283930fcc7e441c59d0609dc7218e5c82f73b5c0858ed5065203d400388e681eb4b840858edb01ea3b4484983211daa1014000874d004735dc0118ece828f09dc70d40239d5e01141bd802281eb424c1908ed5080a001c000833d19c23b3c7a892e1007e513c7b5874d0bee3b4c3c2869101e9045ea27837505ca465c2fb410ba1260f7c0858ed306423b3c1728405000e42ac83b8d77008a0de4180868f0d2a1a5c2ff93bb1d023b4419d8ce08217424c083c00107620f92081c7e5088903d6172830081bf))) (q (q (ReplayFast.packedGroup 6 0xf24673407980c227ec58280771c26386447e8b6500da135402d8a5904be49bc4c1814300fa04b464c407780c201dc9188ba480ef27ec6918ab280c301845d54071872a026a030d1751609016e58289fb156601362d78206809316bc0fd89a101b63d32023d09b198500e61998eb2805b0f5c8594023913e22cc0fd8888802711d400a401199fa166a005ccb71c9a08b472740098b8e0024a0d809b0016023c04580110aca1242008c08b011e45fc00887cc8017171c15c8009001613ec33284d90445003616289548017414c004941b013647942e38097122e002c7bb84fb09fe41e42e990ab009e0034a09888f1436280c4d389bd0ada04c46c68fa71051003681780dc8017245c06b810101fe15fca09800b13ee49f43c240098012146c04b80510b663ddc06980d70202190c9f38e330afe17741068d350681002e00593c51e390026719802f20a63e7c6ce82c50aca094c13c40019d9e3b5c0068321004637540058ce1007600040048ed3000e103408b80f51da900360058ce11d9e028476780231baa001c76b9111033d002e01c80019da2003400080ad037900067688ce100f2008c6ea803b001a00040c280091da63b44173806100163a0c0448007185a032c9dd80c71aee1a8430c81990bfe397403a8cf1021e03ac2f181391d9207d48588ea500aa418a006c00d008e3b42006c00100163a0c0c280131aee3b54006804901da00b2024c0091da63b449dd86a10bfe00040058e83030a004c6bb800d004637540038cf1005b3f3467040019da2002c74180091da6008c6ea800700023b540168f7b19c20cac01d80ed00ed00b60008ed51da2002476984a3005a3cf46bb80e706ee5144023c321037900b60008ed5005a3382000c00d00163a0c00084b909763b640048ed30046375400390c9083a42fc72e844d0bcd00060058e8300123b4c76882e70046375400380011ef6338401d8ed701a20cb46bb93bb018e1a743488ecf0d9e4e642068373088a4a3400a402d80123b4c00380f2801b386c768800d1db2008c6ea8ed703163b3a006c5db1da2002476982e7074a386c006804d0092187c353835927760c84016800104264134752806100123b4c04480231baa043417380470bc607641d286a70c8e0d62024c0091da63b4470d800d009a4eec19082e7074a00b40118dd5021a01840058e830112001c0008c2d240609dc76c8e5d209a3a94023804906b21aa42f281d903ba3b1c22e842d049a0b54167849f02fe369413681a080930004046834d001230b429f8048809b008c6ea810d00123b4c17383a5000e000461686990d3a1a9c3118359240609dc29f8ed91cba02341a6804984261174a72402d9c363b440048ed3004637540038ce10076079c01693ba801b008c6ea8e1b00123b4c76883a5000e0dcc76783791aee003467081e70092423c016c69d0d42188c2ff80c3240900360118dd5021a002476983a500163a0c003804d21962b440c28e5d1dae06e4192906d01be185a005cecf00b600340608d7700163b5425480091da6001c0168b6680b7002c0068ed5095203c40048ed3074e008c6ea83211d9e01241728375079e1adc34992531dad005e1c683a32235003676b8ecf00123b4c0118dd50016005c72e80bf01120e9c0db800d00b6338404380710896060a05fc0091da60224767800b074e06dc006805b19c2008c6ea840d05ca001c190833b161e3b42038cecf00163b5c0118dd5081a129c00380710d9202fc1908442817f3b5c03886c9004637540048ed300163b3c1d3840d094e0b9400380011416110c36e83250d4e3b441ab83b3207501c60048ed300161b6c5054017821e061c2268cc70c52396a006c0c5001a338400b8ce11d9e002c0118dd5000e3b5c253840d0666239c8df88e2802f008c6ea8ecf0092002c003832100e217ec3678ed7094e44fa006c0091da63b3c172800b00463754003800d06420cec768851d1dad00360068e1b0016120400480231baa005c0878e5d03064cd48624017801a386c05f8ec91ede3a9406480c51d9e002c0db80091da6008c6ea800700020334763828703ba3b7400b908d1a6e18e4046808b094635240e340cd801a386c05f8ec91d9e002c0118dd5000e023c38c8ed1019a042c76b40cd804637540c2818d28ea35da05fc00104fe0a0c7638edd011e4232006cecf004637540059207017e33840cb8d7710ae008c6ea810d00123b4c1d3800706420cec0068ed0817f188c2fd86210c6e03140118dd51d9e012400581b7000e0004035807103ce0c841d983e70946072a005c0091da6008c6ea8ed91dae002c1d283a91da23b7405f80cd19c200ec40a85f50c3a108c0c040cd9db20024769800b074a3b441ce8ed506763b3c21180878046375476b840d00123b4c0038e1b021a215c0438d76817f3b5c000832110b6338476d94eb1275021e1bc813a80b7016c19980e91fae0332005ced71db2002476980231baa000405f83b5085a3b1c7678049081a0b940058ce100b60ccc07480cd0bea17dc2fc868d0d220c041bc8d7701160d3476e80870e7206cc0da844b1cba060c70d400b8046375476b8ecf081a3b640048ed3000e00040058edd24420d346bb808d06f204ec0878e5c8017008c6ea8ecf00923b6400080bf076a10b476381bf00123b4c143800b061e02340458e5d034e) (ReplayFast.packedGroup 6 0x1fdc380856114f206d456384d52462436405889b515923864003817f153216ec10c81711cca122c0f98e5f037239847b983851972154c193856b0a1506e6380864f06460cc42858581046506d60128a79028e1dfc162810b287e016c2d68a09157a0fb412f894b0fee1c0437a81b505f62a644da85f11592132400385bb0a0e4cc431541b5804a158416287df09de47640f98ac90aee3ef429183892491042e553810b158e44b457583df1532051c3bf802509aa17bc3578561058a0a8c427856b05ee442c8fa848b00b6001c893941f216e2af44a5817102fe1b8c56e410b954e00940a3877f0ac216ac0d08a9914f217c45648007021626d20d7c677101906862f786af0dea1e3c17c84c7109d051e0a3819fa47e2b320a3c5c7028e2b1c0cf802503422844553805b14f214ac2988ac904462a6457583df136a086417b8ee08343067c02d85ad028e2b1c53c802514122af44da83ed0b8e14ac56484cf0ada16ec1a88006833f00940a38ac70aca0b140cf8f85154d067e0128147158e1594162941f157a0d4c0128147158e159453c91f515920b044da4147804e2b34265819f1532051c5538aeb07be0be43c786f70d6206847f18f2683432a9c7a893471579051e2d8802514122af40a38a9900b63f8c960419f804e2b3453c8025058a17242f889b515924d3416086fd0de21c1489892f303e608e40cf8aa705a236ea0cfcd1b06a61182012c9b5004a2a640d08ac9247e2b345138a790a9244b45634025833e00940d7848b182100960d09167064206d47b78d9b0342067c1078fd11a8a2b2453c8219004906d61908a27051e06845648a79018a1b8c10c806d19bd06be19081a11592067c53c822504323aa42458536834348fc56681af0a5e2a6491889b5144e0a3c0d085c8835f48fc2e38acc8343031416589b500da26d40cf8a27158e304411b864d0de24dc41aa8aa70f46016a0cfc1a1247e2b3451389b5033e1dfa0d0c9b5159206843bf8a2714f24d343798715265506864da877f247e2b34513856d1592067e9188ac70246001a0cdc1712219066626a8021248a1ff48af848a832f080c11f8f83202506469c185d315e10636a408458831736e426d942509c20a44a1c849d19da0da42e6948a8307215c2bc807e83030a3c0fd900d25c505268968b7a827707fc94484ee800f04ec0038b4e82772a242d781490276049c8e9801503e6382a0bbd2b122dd052602d8a890f36235a09dcfc71511001e09d8a8911ae275c91880071695051e23c863e82772d245448d2313ad001e57182190a0204ec5a782b91c423864003413b95c608649ca912d165e01b409d805b026208d40f9848b1aba2d3209dd111225a1f2c4eb8b2f00da0fcc33e8b3b15c6275c8968b2f0b6a48c45a583df04320f2490c8ce6827303848a39096823f0f2417c874e8237348c5064115858a01a2083c91503fe223a07fc5af018903ce11e88d881e30b4c2e4408390a2020a062c0ff020e22cc84980ff06e60314078912d1171031606280ff0eca16147f140c581fe03cc3b080c51c821cf445c40f3916a22b4720811501e621e407f811b13422824448411b81fe388c43388a7115e05c40bf8879116a229411282191cc5045607f8e2310ce15ac2b685dd0efe12044528743114e2a1c45740f3916a03cc45c40ff81fe041c45940ff821e22e42e388ab021e22e429888a90eca03fc433881b02b64b8445888af115a3f8c17982f72411043e8b785b91149041e01388b9020e22d42d588a7114a21e4085d18d1019041e08385f11151041e2738107021622c45c890931159042e3b28584820f22ac459810b021e22b4452811b0be2041c45a410f821e045208dc8a925c203fc4334115880a1d6c06288b4821f1d6c2f888b4821b19d4406410b9166009c45c4107914e2c0433b880d10f103fe085887907920c841b980ff116616ac17c810724b222d2083d3490efe06140a085770bba0f7c9fd88a7090205fc457882f181103fe1b988a5020e03fa085c8a522ea22e2083cdb909aa15742d988a5246222d4081856b0bba487c2a98adf22d24f5ca3f8d0a8207160c8d387150b163472080c4d507e6122c3e88f9b083103fe3bf912d11520f242e3852b116a21e407ac2890e224d32078c8ab01e21d8454788b481e716dc87340f18eca424c2c28b5a81db16c424b80ed201e047c018893b084903b621593d10a26489a074c99313160d4c4bf40e79d462462072c0e51fa242ba072d0af05de13f206fc8f927de21d206dd4091352265c10189ca80471c2401140d183aa18b2066cf71102d032e097812d14e9005e07d8016818716cc2bb80c328490326807811d1bfd031e10c8000818b22b43b2877d018a15d440481410b8e11ac455877f0a5622bc0f888b2818b22a445880c5246222ca062cb911159030e2ae8eb70ede0392060c3f5225502fe2198482815b07cc043c47d059202cc0d7824280f303ac123803d0cad01de463812d0262257c8fe8b0680c311d4923405b93f62c14559829b00ee2e9c02d91b71749016e559805b14b2159458289fb00ee384c03082c511fa44b45b2806d00f22844111808701431b8c657407993f62c1447e805b14b201e45d48077174e28644c1812d1ab901e6030912d13f62c1403b8e131c3223f45b2806d00f2021c044c6e30915021e5c78b6507be)) (q (ReplayFast.packedGroup 6 0xb8606d8d2a859733bc6718333065a3b7a151c28f1b1d0a3617e910f08250a1e2d5899e85074054003402d88ea00b213bc277107633da13bcd991a3d09c67078105192109ae137839304d60564654426f9936325c117822d1b8509b60058cbb045232e2099c13302be0162135c393107505860238cc3204605946d84155837e377c0aa81611c3e33a486490b484d30fcc525425999ba3a5471681551bd9011e0238e0c8477059c0ae8cb0846b3a7c664815f1c2107c673f8cc102ca36ba0a6cd611ace0dd46b2406995fa08d458c806915de05340f842358b8e44b45778afd118a14ac1ef89c916360f2403692e107e6257409682331946183c525893b1a8a394c68a42338f964442109cd110f9638120f8c2f91f0d05360ff89c880d3053401288c5004e2c7c4e485f103fe2c6c034895d025a34aa034c5b508f601a458e918f0df219cc0d9d013000d053601284e7118a28e41f08027163e27242f88b1b24561be433982ad024e04b48fe895c823f28ec0138a3c81ff19f44a24089892e49742158f390735020e14d8fff2385010607f8083041a010400387250bde02244689379054502260208259000d020e0bb8041000e17c446d912d11b21db4722858511a61d6c468404182ee010446e8083041a44b446c81b30201020e02088dd01fe1c942f787230dda05dc1e684ad051210bc46d88d3046a48c444a88d9058a132c3c7882311a101060bb85c702ee0224468811f11b214c4106855d09aa0104245814d11aa020c469842f03e1020e23c808323a507c60f9804110d6234c062801907f102260bb811f11b214c404484a302ee047c46c853106e60f7c10681010a56236c45d8d41043233d20d0c75309d1047e0bb811f020214bc46d85ab046646d208fc5ab02ee083408f88d1095a10bc2e488d305961e8a08fc20d0b560104435811f112a15840d0872483672324062404182ee010410681b311a2056c46a825b04d106ce0f888dd04be05da020c041112a084c46d81f111ba05dc89688d9020248ac14786f10e263f6c12f88d08083084c46d81f111ba06140bb85b104aa0b142b08d5122b242dc46888d511a60f2c1f6825b041a44b446c84c90eae0bf411d88e90dde1bdc2b58fb50d621bac2ee8383090201048ae84b10366422a12dc3ed1f760bdc2178481081e28b42ee4069859201a2109c0c502ee48c446c8d23020107c607f821303e2236a109c1770be2083412d88d904d6277444a82130de21c4c11a426b84b623640bb85f1041a234497088d3085e120a12dd23102ed08d61e68589051e04020f8c17704b623540f8912d041a0f344fa41f191b208d446881f104d34b84469425b8a0214fc23887f3093a4bdc57b423582ee277444a92a90189084ea1b810082ef237c062817711b2084c649417791be031411a825b013607cc0bb425b8e5a17042e285b711b6424c3b088d3086a083212cc76d0b0908d655688de842b3eac945420d818a233c1ca820d11da122c031420d917a08340808235112e4cac389866b25b60312106c063041a15b410a4235917a233c0318565018a040410692c3047a1bf40f9934d27c623aa119c1ff0189085691888ea841b0834062421383fe0402106c20d11de018c71281f31c46026a106c8ef018a018c7128fc703e6085415d41f9887a10dc02d412f94d604bc098891c82af0d6c66a81008257344471d81571c09040611981011112084c1068819269222344418881018a16ac3ae87591f0e1944102802303f226442669491026a04ac2f293e50c0a221c73a92d91fce1c82119c88f020222241098524841b04041068888842708cc431823510ee0b14411887b0426220a11ac23510f9091e33982438b56172a11ac0c502024174444423384660404444825f004e223a119c0c5020208cc011823d10f908ce0808889111a132c524410182023914080875f110608cc4478235013607cc062881b20de218a11ac10108ea1d7c2ba4233910616b4080912d033e1d7c11983c90b0a2202119cf090201084e41380c48203084c0808883110e44b40cf842f0b5a12b2080c213225a171c29592e11116424c47080c50b5e469c2b681011119084e1099111024e223c7e380c4842b3fd404d4213911e354c109809b03e6223c84380c48427223c4418887018a4a447118862841b03142d587231f564444093901510f9081e36391c281db03b42e44079845e01e20faccc509f107be26d831a83cf11bc30641e58fce17720eec5a115bd072e1cb83d0839310dc64641c7858e41220e2c437092506f66388e98837709c433241b9826a066a0dac2fd132102b614e8f35101e1cec11e812714d619fc056419f938221fc4d6829b033e203c9a1812723fa277a0cfc921135a2704692887e81db171c81380ed13c5063e0c789e9033e07cc04d8062833f26b471289e8831f26b403189d1168208f20a3d391163d042e1698225198633a40b1815d1932408c6554025804a051c3bf856102161a140cf8ac909b6063a0cfc10b033e43ac563419f833e2b34896819f159a051c3bf80250a0238644da8a790432031408586c3058a06d4504825f287e2af44a5805b1fc61e320dac0c5136a2a6403681470efe13540128aa707be2bac673924500f9067e08587312531042e085819e831f001c82a818e8217051c3bf80250216097c4a58a09157a) (ReplayFast.packedGroup 6 0x2fc2e392e1002202bc09d812b017e4b8409d801107be02bc163815b0292054c5b48b9316120f2c036843d053634440c080a114b9054e219813102a62d7403683cd0425054e21983cb05e6084c35f806d0fda2dca0a4c8eb120223dc12d8906827702fc076412b8a6e2e6c0a483df121a016c1e4806d0262048e0fc8212817f02bc8968d23017e4ddc5e040bfa25a4b8405780111a462eb45cf89110866056c15a8bb881730a342cc813a802302bc00885c71c4614da008c25f225a4b840088b2112224d0c5d6401183fe0042057c2c70b6202bc05c912d159e02fc12f877f151a048c6a88a2a817f02bc2e382c701724b8455b912d159e031455582fd017e10cc012847703a60bbc1ee9023047608d205fc2fd0b8e4b8489680af044a031407a833f1a963c9c1e58024817303142e38a9d0a6e01b49708ab7086e25a455583c905ee0cdc35186ad0d7e4b94907840f082a0d2c56083eb024e11c423390bf02f2403c59483df025502be2e3852b0be2031416380af00c601b405c847d1652054c05f8d4b1a220f340124153818a10dc21e8ab50217391401240bf8b920b1c23e8b29018a018c03685b11aa228a4147828519ed02e62e3852b0be2018c06292e115522ad41e4843705ee341c7078f26814b17c497083df1fc62bac0528be51e4d02be2e3852b0be2031416385b126ee018c012806d087a0f345c880a5015e11f46a88b29041e336c97088f0815f4b8455140a58be20dcc17c83df1e4d028659485d3014101de03b80bf0a02171c29b92e1015e042c0fd80a51c4602e48ca8a4b1d62342205cc5010b8e14dc16385b101724564278855d1c6e100c9bf900f2902371a05cc1750b62140490c85c70a6e4b8407880b909ae10a421385a729023ac205cd0c9034e414c0a980b9201e367413781f102c634a205cc0f90171029603b85c905a614042e3853707f60ffc2d092e10b620294659933909fa3f2c2ea40a58a0208943a485c70a6e0b1c4b483fb07fe4b8405281758fd2005e24a8016814b350c8298c9102a5005e16384771a96491c86883e3014a005a057c5c905a214042e3853714220b1c2d891cb015e05d426a85a729020a946a2811d279102be2b283fd07fe2c34057803482eb14042e3853712c620049708a191422088c1638565014244cc0a985b102ea109c2b29023201e04742d384f304fa34a413781a302c61ba20bac2c7239614042e38537142212842b2825302c34e0c06e4153841a0f7c0a98219118222fc461825b1189054e67a820c821714042e3853725c20b1c0a9810b113603b444e896911320f7c9c4410b82a614042e392e100da058451a8219021603b4450410b8b8e14dc97082c712d229441e4810b07be0894776410b8b8e172423b84c50215058603685c70a6e4b841638437026225a40b0847703a61fa46a58495098a12fc3bc83e301f63bcc1128cac82c30f7c529821282a714042e3853725c208345218a330432054c33786690ce21c0415886c5269a165452687b1148e10cc95c4153841a04c480a8a3e80ef02fc2e3853100ee4b840a9816102ea296c51d8219058219a433886c505d6165415842eba57210cc9bb8a64858314c49708153147649a452d42b59cde4c72158c29b0b7619d43728a8b056a14241f5814b1f9105d626481ff245a46ec37c8673202628c20b0c8932376227a0a9c1fb1b02054c97193a1055a165c02081311b822c1a0a9cd810a0219bc33886f50d8a48ac463815302b7126c0ad41539b022c1c588931d26ee2c6203bc50102c2089412a80bf0b8e44b4970833f067a2ae46a581751a46414c03b8b0711fe2cac10c8ddd1dda05640b18e1d02a63a2203bc2b10432231c57f8b1900ee10cc1e58e048563077409888f512160f2c770840d1dd907766ee80031bb238bc6eb4175a7be046452541618b8e4b8429880bf03ba46ec10c829b0b7614042e482d305a20ac433d8701269a05843fb8561058e42b46dc80dd01523bd456c9229229605d20b0c5c9044a0b4c489810b01ea059c0b041dd9a462c1c463813126ee277458c8aff02b610cc5888db505e502e68649023201e02e40d340f58b920b4c1688d292452452c8078c90817f140411285c7018a0b1c2d89377004a0c0c97080bf086629d455a87d9099215244508d5102b62a8c55883cb05d6392c2b5877f0bba148c2b0909d039e077477a821121b605d205fc501058e089418192e101ea056c05f40f58b8e17242d88d5104be083c128877f05a234a48298ee51af60d2c1608a1c817f171c28082c7044a0c0c29b8967017e1f5c5398aa315522a9410c83ed0992152451080f51dda0c242b585810a460a5476543098b760d4454240f584320c841e28339107e3b9c7718afb05c63bac1d293bb0d321a9c07a8358817f4ddc01282c70a02089418180bf157e120c55840bfa6ee009417986bf0de20f2c1638501044a0c0c05f8a75156a1f6426485492262392c5c48a2303e61dfc182c56b0ac2055677a8522817f009406280bf0fda29ec093821902aa03c47454303a6ee0094280912d12d24b841b883df1fc64bec776821914e629dc53a825b14e10c0613e805115b10bbe163847703a6352c0d58e0f21923242175c2190b760f2c5c492f10b2e1c5438d86790de61bac15a850b02960574183931909610ba6914914a85cf37246e8832f1b9d)))) (q (q (q (ReplayFast.packedGroup 6 0x44b4829833f067a000c00c8017041e015448d8dc91ba2372c6e78d9f1b2a485c0bd401780060954162822503ba028400b8219127e3fc44af402f805e48a4111826e802f01ac4c3898f12c2253c0ff8d630536193400b823712fa0a2c2b383010b2102866688d4f1c5e2b6a03fc20f123621cc6e88dcb1b92485c6e74055841e33446698d171a9e2b6c90b80228073334468b8d4f242e2b6a00cd0c9003100c6001820f0062370c6e88dcf19a637246e59217197d00c648d94090432357a00cce1508550036005912d0022049c8888b13001a1f848dd912d12ce1f840068031003204345494031928e250414f84c90b76043437784e908161c7c0d7400b802216c40188127044a002c371911116260aec006821919ea0b2c17690ae801b51b40658959026224fa005c5c905a2049c888800b044a00348298d2916260aec01c946d086e032c4ac40398296414c2d882190b76403c15783ff023a19ec2d38701098e142418382ca8017171c01c800d20a6089409380551a5244445898865001604ec0628d8128d5002e03f86e91626002c432407f82be4a9a005d0c90296058c06281fb0016061c43485bb1bc501562e490530126049c14582dd01f21dc405a91d3003a2c4c807812723a621946488d01004613ac3f0400d8b920b4400640398a6e135c124400d8b8e00e4006853680730894093803904720154888807f027601f400f824c80ff219406281fb06fa19bc96d946a80ab00e4807802f049900e6112805500fe403c093801d00fa34a488888650576321c01c8165018901fe8648041201e007403e8d2902ca09b4643893519090156093911110ca35ec49b82bb02b20314020803983f635ec14e828f00720602018c2250b8e00442d880a10062048c03f80f302ba05e402a937f085204740a8405580aa172409183ff02ea0b6416281110f56403c648820c82eb491c80785c9024616c4215838b0f56083464880f702e905762e4812300fe0426168826e81e71724168812300fe171c2d8826f01e605e40c98109085610942d2815c8213048c3e381a51b3a4dfc80790c1021106962e384f3107e16c416291cb1e062c320c9c5c90b6205d4585417989ea14da084cc91041a042465f417585b23d9a0aec5b10b8e1d240a8cdab26fd03ce091826f01e6403c1ff811d1b5503ce001842907f605f40a8820d01e632fa0a8c27704e208b464f8ca1194a485c65140f38f5604146b4407fa37a215c03f807d0dc61d1407e801d26fe403c1fd817d01e608345378cbe81e7096411480af9b5e37440ae8d948063004405f80af006102fe30781431d6203ca018c0bf084200c416281510b8e00c42d8900f005e04742d3853709e62892018d00f0062367418f902f04dd05ce06b9007201d057e00e900e82a3172421085c70b620b441378f8100aa403c108811d210904ae23a895a817f172405f82d3192102fe00880a1197e16c405f41099a9e31fc68b40bfa24e02fc04982ed215e35d41c88cfe817f031402090150ce218bc1768eb120ae064c0b889070432230a050c011014202fc165820d024632646ef810902ce36c458581051701048e13481428213171c2e485b11bae32646ef8ddd1bb2059c0af92171b62365c00182dd05b22c2c80780f704de3d9c27a9228817f46f442b87cb0dc61d146e9800303ba09746e140a1814202be03f807d01ae5252050d1270142083405790af1d6202fc0a180f3a0464f7205fcdd71932377c6ee8ddb1bc2057c2528d971a6643242268da0815f00c43078c991bbe057c8078d96814333d4857860f1bae32641998dde80ef37746ef832f1bad005e0ff82fd0555004603b80af0022005c4ee85b10b920b1c2e3847d05a61de405f80a101e64dfc22e842a81e7172416382d30b62171c29585f108fa2ca41688779017e083c05081690a2e32b40119005008102fe23e83ff1d763e2c9e440a188fa4b8499d4017817e03c40a880a1003a00bc2e482c7215a16c42e393c90a1e0ffc21385f100fa14ac168825309ba411475d80170256174c1b340a182a203c405f85c70a5617c497082c70b6205cc07680a1041e15a443792f91f964cec09188570f96071a050c5f10b8e14ac07880ed07be05cc0a885c9058e42b497080a102124ce464880f282130b443be810882e7172416880f10b8e14ac2f882c700c603b41ef817310ae1f2c82441738a4e33cc28b822919e9048e1ef8173041a23cc0914173992246840d2817482a343240a885b102a5054607885c70a5617c42d885a10b46143c92e8d85002e069c1ef90531a5d03ce02080f302e6054205fc5c905a602fa0bac1f902663cb45aa4153a01e052608e924c827709ac69440bf8be2171c29580ed07be02fc0a4813b0256215c03e81a70f7a07da095c20f192204aa09dc5c709b60b1c2d890c90e9206ac2d385d308e2047409d937e82930b1c2e3852b0be216c405081150ac211c4697813b89b6144c7b58552817f17c42e3852b25c2136c07683df0b621f2c8228145003e08841528d8507f602fc2b082f10276434c2898d2e8277136c71c85510a5102fe2d885c709b641142f8852b25c2051400f82a51b0a08848a587cb01da0f7c0958749017e08e40f7412b87be083447980230247336476083331d8902fe3e58127017e018c3b9806d024502fe0ff865b0f2a01b44cc401180ee) (ReplayFast.packedGroup 6 0x5c0da89ca802f005c3c48042802f212433786710dea1b1400b87b700870b5c4f140398062040449189c313e2212433786690ce21bd436280390be227cc2dd84c923b23d9420385e913a500e6202819f171a1dd2018c4050286040409885c70a62067c0179343138500be21b82f71bf900660988929139227bc8e2866f0ce21bd43628017141e14c40cf82f70ee9005e3ab859508250046006800b0022040400b92e126ee016a00bd37726862722008c00d0b8e002c08080170a624b84008825f137e4c944fe8a0113aa4aa4056899c8023171c97085310be204040088433138a27f44f5829b079627fc26487af0b5e46b469c81f3133a056c4fc8e4b234e0c1450040118b8e14c497085f1020200641e589eb13e6056c00840198b8e14c42f88101003204c401789cd142a27cc14d82fd236100be080939b09020044238836520ad00460988011170e364a008c0111385006697085af13d617b41794017801a16bc0058101033e10f42564011a66e27b2006c00b0022171c00689af00320094018802f02b626cc1798039033e096c00b40398a624b844db92b3136100c60808433002d00be4d785c70a5602944db4019a6ee0032008c00b001a388c006825f0efe26dc00889b90be2067c3df8017a5c226c2008c9b70efe16c493d8d51132900362e485c70202247400685f10a6226e44db84c90022050c4d8812f002e26bc00c8025038610cc1698dbe80331e842c2401782024024474843307da009416d89b2802300342e38531123a0404722802503864444143891d024e3d444d987f11355003648e85c70202067c0068123017e14ac1438f8d17c60092006c19f001a171c08085b1222226c40978437194a37f417d82f706620c9c4db89af1c0a3804295856307660394393817304e100362e3800d0b92171c7079053123a040419e801902464444097800305a600e2006ce0f20a601ac48e8101033e46f43e5807d0dc608cc9a0801f003a26c40978221201e10dc0e28003015e01dc6f68dfd03b60bec31e400b8b62004400585c70a5e14ac0178017001a215c3e5807d04661d149a0801f003a403c67c80ed004a3f8c01882a50b4d00c61fd817d00c6345c3b48946801b171c29780ed006203142e3852b0a5e16c4012800d041e48a4021851700c610f488880f480870b1406280630086149a006c0250062005c2d580c50b8e14bc006850f0a22497424091111fc634a41ae85270132250a006c0250062005c06285c70a5614bc2d8800d00c601b421e8ca519b607f4781937f07e621941e682c51a22010e1ef8567201e3434648400d8b9200c406285c70b62145c0a9800c8063171c295852f028609a4397831d0a2e3e340318025018a01b421e8d2920720f346884017818a171c295852f00c625340368031002e050c134872f0a2e010c21e810a808717240a180c51a520b746678e450386009200bc5c70a5e14ac01880c500c601b402180171949010e21e8437004a46fc55a403180c603148de87cb00fa1b8c1198745003e1f8455a82e7044210dc03b82291bd900be00585c70a5614bc0088d2300c6005c01791bd0f9601f43718745003e0b9c1108077045237b46f3832f1bd500be00b85c70a5614bc03188370b6200bc67c803107e6109c8888457008601b4a0280531c8a19f49e983df00b22e643b9843d1a21010e80188c68063005c2e3852b0a5e018c0a1803100da329421b9003160d00c600b81430b8e00bc295852f00c616c447f88c710e2470c33886c500860c7428b8031041e01141f681c1120901160318a1f08220ccc19782f7085e328c47a890b07b61c9a021c42907d6287c7ca8410806304242e4402f8b8e14bc07685c7002e00bc295852f0b62050c03180311196403c91481490f5614441ae826e8063143c0a9402fa046444200bc5c70a56049c88887e0801b324416e813a8017002c00885c7225a003400b9093222209a4714872f067a088c85585d30bae00bc3d38030805f172400b83f3222242ac02182d3005d010e864819d084d00c6a16805328f23e5c6fc8cad047203147018040805f002c00b90930b8e004488882691ea2183c18a83691c52088c19c833d225a1cbc7228405064200bc0188059008e010c73e8e7b06f60532021c04502ce010c062887310d246ec43840479d8a2e1476140318b9200440058321225a005c7229093222209a42e3833d067238a41118f510c1e0c541b4802f0e5e0fcc2028031008a010c07f895712f646ec4be40459ada320c6b98d6f1ae200fc02240438086062465b8e571cb201bc72a804582ce045a018c2d10dd100be1f984050b7a00c402a805f005e070c023804480bf00940ff8b98808b02146648cc3196a33346408ccb008a017c0ed8d6b05ca05bc2ef4047845601fc7428d5b1c7e3a1c0238e3508463a3203fc1671af1015606281ff11e900c602c822b007a00c402a816723a2205202ace851ab60de474340319dc62e14776402f81fe07fc4bd4017801a002c89685c70022050c07880a1219200bc829833f067a005c1128030802f002c2e3802f067a0cfc82980a1219203c40088143001a44b400b4031800600c402a807e805f1724050800d0022050c005912d05a200bc80740a181e200440a1800d014232440208143192202d6062829d101e0312050c0f10022050c006800b0b8e)) (q (ReplayFast.packedGroup 6 0x2fc06e83c30776260205fc0c5039e1fbc08040afa84a1e1c053836111f2139c60582a728723ef4481824d22be116c17e8c1b22d1029e15c87870ac2029ca12942301dd029e2b090b7120623343c389170eb623e40e881cf1ce6029a056d0130081029e08082b9018e089c0f68222814b049c8df8f7081470e54895409983f6223a04ac28f0ae101f65578953013a28ba03dc441166649ca03bcc0117f61604602406f85060092010c0210ac20a9c02cc5b500420634005856100be0b146dc8f930f46507c0298039052a0da47de8059014e066413e806300a20ae429c82df1a1a327202cc5b5004206346dc805f0ac20b14a0f87a306d23ef418f8f9300a600e414a800b1c8a01641ef82790ffa432c299806280b3008416285b50ac23e4c02980390f46507c0198db90016017c1f98369006a3ef418f805907e616d42ed854f023a4f7202cc5611f7a0a5488580630422369402c80fb0a65014e00d807a8043002c00ec05f058a208c01080d5003a00841628823002a07cc7228053003600a4069813f03ae198c11e809480a70fcc162801d104600841b780151c8a017c2da80530aca082c03e82b902fe539441283df05be0a54a3c85c30a461e7c3cc83c10a763c6c7878f171e26323c6c580a31ce1014e00e82c5104600542da83f31f02084400e82c5104601dc00a4021803a0b148a4882316ae017c02990330041014e0138e4524e6171439986eb00c606fc0e7805310960f1c4184053804e391493985c50e6217bc03185230ad61dcc2c1401d803a11ec722805f0b6a256c31f83df1a8e014a010c47b058a1de401040538a7a013e15c8f16804311ec1f992d7027a3f2c578855f01b90076722805f058a208c1ef83f3058a208c02f80d506de01bc00f801d054a3f2c2da8e4500420ae46a38e6b1e2237c407480a501cd00862d394e50042006c00f82c500ae014c0278a2504e6139414a850d0a4501be15c82c51046391402f83f30b6a539406a817f06de01bc81a81d701ee505c20b406f9a8e0f7c16f94791cd63c4404c806f1b0d029609680a18fa62a4204cc3df1a8e3a5a042c2b901dd01fe812827c80bf01fc888805f25c21cba03fc00b00fe4b84888805f1f3642ac1f982c50b6a0ae48bc89e70e6e0414842834880ff444402f92e11f3629141f98e45212616d47cf800b052a01fc842853480bf017c9709093148a444472282c500160a543a68b230a6a3e7403fcdfb068d017e16290ab0ba64b848499111148a09d413e822721961e9c811800b0572055a019c03300bd01ee015947d00d5017e2b084e30496017a03bc057222101be0c480e880d7174c034c21116d501869708f9680bf1fec2aa405990ae2ba403d40478572011a026c4c9062d011e005804700be511c026800b1ab2011c02f944712a20a6c7c480590b9617cc3448069268605645a182b3210616ec0308c7880d30a6c0058f89120605dc48c8409210635fc38e806181de1df448b405f801606147b88059801635644a891c300ab19cc7c485ca809b002c15c8ef912a235646dc80ef009a24c2023c787108210cc42a40399b720372018c0270f8900be5fe85d8805b068c8bc40199b6e42f200bc1e12151004611e8040801b050c8298ff30361002e00581010b8e003400880170032474c097802d0a62067c0178925138a470c33886eb01da016c0fc83cd096500be2e3802d0a62067c2958101002e00648e9812f086e00bc018847508de10dc02382070071011e4e38a0523860f3433886eb096500c6080819f086e158c2c88183194a26fc4158331064e38140728e00805f247c103849b124d00b6016891f0536005c00c91d3020204bc407402d8202005c00c91d3025e00c4017802d13fe27144fe91c30cde19a437a80471a762672023d1d3138a0a6c4fe89ff09921eb43d483730b8e28244fc8a8b0562086c29b832107de08143c0402d805e040400b801923a604bc01680170ace282416281010032474c0978061200600e64e383ed139210cc309402d8f8e00b480182e1139900b608089cb053600b424d8a0f1b22281a017c031020217c40cf802f05f64d0c4e5402f8202005c00c91d3005d00c608080170032474c0978dfd006217c40cf843703f227f423a91d50b222672018c017003204048e9812f1322474c4ff89c513fa470c892866e8033424c0a140178b8e040400b8031087a067c2f88019024e183c0a1812300d20cf47a88b0300aa016409381c325a6065404990230265006600b8031020200e42199111003100e60809111025d00c600b84a30b8e16c401885f1033e0f7c1e6803922220f7c01c83f3024e0a646c24031802e011c0184055a006270a023c1010796248c69289c28063015400b85c70202017c0348031008e04bc5c68dfc8063171c00b805f00d216bc0808339222208940978ddf1c0200c428291a680d3048c19c804480bf16bc08080392222049c93a8059a006247a02ac0170946171c08085310a56067c1ef843d079a00e4023d111008b02fc09140398202050c0978e04806324b469289cc802f171c018853101da00c42e38531033e14ac00b805b07be08cc88880bf0a4d00c600b81010062016c4948069141e04b412391c280630404722802f825e006680189c4802f171c0808019007200c42e48405028604040988017005e067a00bc1010262) (ReplayFast.packedGroup 6 0x4db206fc2c70a8903562b091a301b9033624e80d5019a009ca12897281ab009c06680d501ca05a48f88f05029e037a072c0d5004e033407240d581aa009c06687e301ce11bc31f859f03ce118c06e82950caa02ac79440e7804e033453d85b905b600943c58a7f1569035606680270b52020406a80df02d2172c34480e513c229ea072c5a90b961a248ba882115c9037e23884630bba119420083bd06d63e9406e40d5819a164c1fd846f1ca103362d993fb038212743e080cd0136201c63e9322819b388c5af40cb950208644de40b790ae2c8a03fc7d504a6007c05b807e818f10ec2178ba2818b203c2cc8d188187424c2c9405580aa2aec5a193a1140502fe2d98a7c81730bf40ff80b8817b16bc3ce40b58e46085424540b39422122c12940af8b5e4c22056c1fb05450076395866b003901c603880b3015a0b1405e80af016a02fc0f980c303fe281400a8823110a1f744fc40c3976a1ca448240bfa02619cc39a85c10ca6171421f8c93120902d60138b44815f02f405680b5000e02bc9488021167d02be4b5914914322cfc59c8431015e171205ac0ad017a02d41ca8565058a3edc04d882310d902d605680bd058a2dbc05a81f3002a208c7118b63152e3a7205ac23d015902ce038800b168e002c05680b5177e2b5439186ed0b9619cc14e823d101e07cc05f80b31776494450640b38aca02ca05fc29d101e049c8fe8ba30262001205ac0b50177046c5dd40b589160e545a340b3824e262c9d88b79174501c6056800b01662ddc0318b2d053a01c44b88dad16c608f40f9809b2256158c8fd847907ee13541c7407180c6388c03840b381662b5405a80c30ec2388c05d80bf03f63bf2061c01503e602fe33690131f7e2b8205ec61522dd02ee51b89391f7e343c09a81f3024e295c8e9809a816b2834531828f0082245c0618bbf19122d1a059c0b314c628345dd828f0cb608e4675864d0462085c58b8d83238e2efc2bb831321f902ce05987b9192502ce5038a6103f63efc58840ad80162b1456a80ad021e1f6c2c28025087e1cf2056cac5154a043c0568025087e171439887330bde1bac3aa40ad9c8a2b14056810e815f1ccc37587310bde34b2056cac5156210e42e2872b15aa17b2053c2cd022a158414a805301ba39cc6d48556814b1dfc0ff8bc8813344ac29a404792ca24bc6c0893c80832c5c5068d8114c500760d98024802324cc4de4005802200742368af50082001448c80c50b5e1c943818011003a11b42da8631122e0a5c3f98aed06d50076052890f008223e40028011018a16bc07387250d5e0dfc00e92e101bd01068498011818a029c04c8005123202946bf8041018a0b1c008834b120616bc3a0872521e21b1436b870302d24bcc48b80ad08fa460c484844d008e06fc0d5933b08a2044c08c86111c2d011e06280a5000a246404c80411afe243c87880110b5e0d2c0b480ad08fa460c484844d0e821bac02384ae815b03140028919013201046bf90f102d200441a58f5f01cd02660088005013228644b180e681330264059847d00220d2c8614099814a245412a80111206001448c80c511f251c407382fd08e202640bb80110696031487881692305026626581850b5e150402082412586381c3908713040a07fc30085868023026411c80111206001448c80c50b5e02b49218874815b03140028919047204040578915143202b2057d0e522464942056c005123208e4052890f11f251c40568917015e1e1c2b582b927c2177407784df078502be2a3926525e102b6267856d24a902660628099020e02944878011013207cc16289030aca09ec04980ad143223e41bf86af225102b606280a79ee249840bb4099818a08f40bb40119146031404c80110189029600280a7014a02b416d80e7015e228c06f8e451ee2050c05d80cd01ae02f407c836d003e37a46e6824f04ae3792057c005014a0b6c07388f9123202bc05a89150996017c10682f90342428205ac47312b502be16d8909015a21d40628f71033605da056c2db015a029447c80a7000a246406289091c8a240c05789170cca3ec410688a302020bdc1e4828f03f63acc85d8ec0815f0fb43fa84810fd102b672280ad024e24540e98477014a23e4002891912060bf40578093280605a405a890926061af498940b5814a02b48ca8005091e42fc93f8796815f02b4052891511f2240c17e812703a6061405384a3000a0314057840326724f7c0a28d61191635b401b81ff039902be47c80051212039c1c09302815b001448c891503a611dc16380a511f243440d5809302d202b40108903043a242407382fd0daa4c4a056c2c708ee074c0d58169000a246448a80a511f20314451826302ed029605380051232031405280af114602d40568914816b388c05240af83a60b1c23a85671e9202cc77a913506be35f43d940a582ee029405a40ad832e0102053c0a703e602b406240a78ce648bc0624005800a24540628041053a16bc3918fab2502122a002c177119a029c43a80af284a001405f88f8800b02bc2bb94250902029c43a80c505220bfc002823912120d2c84181710d0d02fe24080c5017e125c48740bf8b5e0f2c7dc92610486061c34493ec815f0314466829b122e46dc08040a7818a233405388a3015e245c6c0888e815f029c45180410f0e136ca1280af0ba6))) (q (q (ReplayFast.packedGroup 6 0x1ee0158c1718263054116864080f30c8403c85f50d2e3fbc03d832100560214025cc4718523114171822b009502161908069845e5164034830d185d0056000802f237200a403a803527c2005203cc02b102a303c03f8c0c80cb04142164015805617442e6827500f217d40328321102a00ac2e785b30b62173403f8c0f07aa0054713407f845e214a03cc3210d2e01ec03c8c3d061a30fa03dc321183a0c3460d40798d2e0c840158079188e0c346224079864208bc075827f03d501d601491b9005e0c84000802b067231346118035045e03ac03985f50bee3fbc3019459186e01ec62080790a7e12d403a8c7b0a8231ba03dc02b0ba217340f4842d01f609f4126407580560ce462688e5291e0dcc8fb8bf2805300bc190800100ea00d48dc8339184600ac626822f01d601cc2fb86030a0200a403d80fb01b901ee611802b189a16cc2e885b10b9a09f45f98e270b260dcc8fb4075805e0d1c2808be680d70ed421240698056311ca2c8c3080cb16c415c8c1880870c840158073102a01d40218c0f02ca01945fd4063864214040158c7517ba312c634803d045e03ac630807305c617d434b8fef06160eb463b8515186a012e0ed80ce808700ac07580e117d900d601a8bd700962f3a019c367041d00062d882b9000100be421801317be010c63a400198a200ac2d985b118862f5401f8c590a7a14d419c83210a02314c62b802f000253342fa8697061900be0158c4301d6173c2e885cd1c6200cc62d802f075a059486740438666318a01ac03f007a306a019c057209d00560e5801480573ebc0158033052a1c5a019c5b30b62083c0048e2705a23062016c0091c4d00ae2d985b10a6a0b4462c40298b9e16cc2ce85b10b6a1734047809101b246142ac8c4118de15fc63d854110ba218441e877f1022211415088588047389c5fb401d98e62f7ca378012803716c42d9820f0b6a0ae45ea8c190002389c06d80230456009c4fe8805136d004e005800900c6006c26a8b371542028c59b801d149e004c4bc8aa116c2067c9d0865d0159006e5508b37003a293c00d8b8a803b2a8400989790b5e172c3398b37276201645b64013966e004c5bf8aa1105a067c00e8063143215945b080bd047a15ac0f98154803b1a7c527401380261ec4031401b9a7e063a009cb8b166e11dc550806312b6067c69f8a4e801316f400d802b0aca256c004801d002612dc01684d5284a0c42009c01b0056256c0048013041204ac0668033044206f4019801b0056256c00484d3197a0074009820b041216cc014849709ba034c09084c2805300ac00d895b0012004c0198fed025632f41048707054a00a42e180e7282d00ce00e801b001216f429d8e33076e200a00ec01d005a002424b8645076e130a016c02b00360024383812b058a15940ea82d500fd007600d800928fa00740ea8038803b006c004947d0086006c015895b0012004c16285b305be0a5413380a68013002400d947d003a00ac16285bd00720a5407e85448013007400d802b058a00240168b31016d00b600d802b0012026c0588565058a2dac2d980330b421364a7280691b75002600e801b0056256c2d982090416146c129802d012e002419e812909e63c0c1529329006900b642b8f6f282d007600d802b09ce0074016820904164bbc034802902520a94598807a80d30a542e187991a622d62016c01d0056006c2b282c516d6170c4bb8d310b7a0d0c936401d803600ac162801d013602cc6dd401d8b7a00ac1628545003600ac10482c50aca1b9c4ad82d3003a00b40e780ef282e14b47558252803b00ac00d8209058a1594373801d04a609e41ea8d3104160824034401d80d603340bf81bf0056006c0f982c50aca256c2d98f911a1a00741ea9417090200840c685dd08fe24ac1c8406b83e600ac2de802112a23efc5ad406989422d6200ec3e9003a1712019c5bd01360264a15402b803600ac0408031212600cc22092ee8067006c015808100621d84849886c8063207423a8809092e0b3c260402b805600c46988977011100c601580810a9600c4401802a806300ac81383c5116d00ae018801b013607cc0158d5510d900c600d809b0b660fcc3868418805716f49778e252471006e00d8593212603245be401b805600c40618977003611f40e881cf01a9006e061802b0ac200c44bb82c7019a16f40198085003601a2015c031018603344bb802b039e0b5406e919908a500ae4bb802b01ba02a403585d31dea25dc7f681608063030c04681cf05aa00c46d380388063030c064808d00620b540df80270b8a1cac39986eb01564b0c0128e47155100c60108030811b030c01580df01ae16f429180d70f3e0f0429a83411a2501ae16382f480570b1c046802b0036022c03581ac81bf170c06185bd01bd0326061836301860f4c2c940c3818616f4074857709b6516c0c540c3818603b407283b712ea125c9358f39019103b607286450187009c07292ef01da030c3e240ed804e017c3e240e581ca03a6013897281cb009c076857701d203940788b8316e216a439287030b961a2411f849700cd03c62de9175023d03b681380e481d30394813802701d245d43ff40e98aee039465e85db01ba20d400a8fed01ca32f406882c50b86037441a801501d2174c2ba40e984f2039e40f880281cb018c01392ef0876) (ReplayFast.packedGroup 6 0x4fec24e8e6d22c60ef4000836a806f39140048b5300120b6c008877f003e264c0dc8bb2803f002450d8009006e00f45e2801f17421dfc5a98861047a02f40f980a50ad615940aa4037801200da00fc00916a61dfc711801f007500f600482db06c629b43bf849901262c9c2768a1a807729b4019820320263eac6d9877e806f2d4c3bf8a6d0d3e286a013c027002100d617b8012801f254c5488a2f273e1dfc008825101420b0c2c6868906a6090c2e58aaf00663e2460387bb001d00ce01a800515a600845d78131006500d65a88ad314d208f2019d26116a100662b38475003100be16d801080030004576402b80020632014c0010229009e000886e8047000431f401f8002354200ec0012089006e0008984803300047c9401780023e0200ac46f002100362ae81f5001900460058009158a02ec56a8001002e159400882c900e24e141538015176d005e00b801100321ec424c820114c62d1c5df823f002e00445cb8071079216fc07c825125ce3bc200ccac500e2298c5db80af1419005e56280bb1c460046004800b00222eec08d8ac48023002c0048ac5162e0a6c4c5801114c6283402084ed122e02745cb8761002606040368004802b031c2564011801600240088b9700e2262c506805917460724002401180160024562898b0aca0b14038832110462e8c93681f320dd000e05f8002801b4f84a204001800217342e8800d0b66083c02890d503c63a9a006c00d0f220024000802b0b6617442d885cd1842389c829827c801b00042e785d10b6a00342e6802b0ba2004413e80090b6616c40114011a0a6000600a8001005616cc2d880170a02004400c801b17a630ec61494490c823fbc2fa801d064214f4626401d805616cc2da90b900e6305c01b803b245205145fd401b8032004400b8501002a000401585b30ba2173400d820f04aa0d9c0ec801d2892007c61982810cc2515a00fc02b289217342e885b3041e0d9c0ec801f04aa48a428085cf0b6a009c0148073007605145fc896f00ee05ac2898bfe805317d42fe8fef0cce515c149827f184d009e2d985b1064214f4a37401d8022173401585d10b66006c107836703b2006400b8501002a00045ed8bd10b02009ca2b4019802e00540008019003a46e42d985b10b6a08b46198c370a7a00a41748bf902ca30d2014c501185e513c2fa86970e8e0c64618401d8056310c2d882b88023000401585b3003a083c0f1901f04aa435402b801118922f4c5f68c4517f60dec198918102ca312a008c011003a078c86a8057006e16cc1078255203e005c00a80010b6200a41168c3317d630bc5fc8c37217a0dec19889bb230230c40b285810a2631da014c001003a407c0f190d5006e16cc1078255002e16c40174011803a407c00081e321aa015c01b85b3041e095400b80150b6200a4008802f97b62f2c5eb8581217a0dec5ef8be11376144c5ec40118b9a173c1cc85b30b6216d40178bf118be30045c6832102720024008402f8a0216040178c63185e31940b5851318b900be28081250bea17dc34b86030e8e42f45f98bf50a262fba014c02b18922f4c5f68c4500ba049200ec02b00363134015801b182e005461481db17a600f40009449189216c400c80170a0216cc29e8321217217d47f7821f189e144c15b8c468037005400c80170a02000400d801d17b62f442c09459004f2f7c5f0864b0a261a845ec874717ad007600b85b1002a006400d8501000200ac2d99449003a30cc2c08c37187214f42898321186242e42fa86970e8e30ba00ec0170b62005400c801b007a140400085b328b23fbc2fa94cd064214f4639812518c5006e280801500022f3c6098c1f02d6160460e8c230a26309200cc01900362f3c1168c12803708bc3b5401980562f4c60b822b1851005e00a8001005616cc2d8853517be31346398c3728920a04116858118f6007419080171bee31bc00c8c23217217f4333829304aa006a00cc5b3041e407c12a8bf31cf2407480d40178b6216cc29a8c730056313411694491882005c0ef801903e6002448b8a1722621be433985b1137a00ac62690130489006600b802b0b6617442d885cd184609d40b680271c4d0056000802b0b6617442d885cd042e005429a822717be313463980170032308c13a822f1c4e26944d185811b89006601585b30ba217340f08032802f16cc12a820f0056313461182571881005600a8001005e16cc01f8017041e005400080290a2a006401a85010b6616742d885210a7a0c842c08c6d18ca30943a3903d00fd00fe00a80010a2e147c639858118f5005e00a8001002e00be5ef851517c216045ed4017802a000400b8c6718d614542c08c6c802f000400b8515005351a41a28012802f095400a8501000216cc2ce85b10a4214f419080190052319401f87470d321a8430185ff217a01fc5fa8017184900a62c08014803316c415c8c54802b000401585d10b9a31346248517188e005400c93e104e900660158001189a145c6238c49002a305c2d985b10059005601585b30b62413c00b820f188a00dc5f68255003100062cf8001076601aa000c02f000216cc2d8801518ea308419c80630a6900568dc802f06420004015802900ea00d400a807900ca012c2fa8043182e53346094043864200ac03f8c290456010a025c02b0d2e3fbc03d80690095)) (q (ReplayFast.packedGroup 6 0x2cc480a910d0ce205c43628089006e00d498140018006007400b801b053a16bc000801f011e004c054800d00b600241a983ed01b201c2004c5650036007c0138009005a01c2009c00d0006006c00e808f00b60014098806f0ce22cc43628012803b005c001801b0002007c0198f5300ee005c01780cd06c6066c04640038002007c00b8003004a01cc69f80768007005c00f802f000608fc00e8091004201040b893108043007c00e8017047e00bc23b81d3007e0a3c010870b0cbe09840498044804300bc00f801d01220d4c00b823f0ff202a465e825101823bdc1688eee803b005c11f80cd1c05000e066802f002e012c04b9379202a0d4c337866903361c0c7da80850a860b1c23b81d30b2a113c22a848102d20352000c003002e006c00e8001017d00760018561003a15dc7de802b27ad0076001801b058a158400b800d1b7202a403885bb00ee02ac40680830cee002404580b08037008401240038006006c00b80cd202a19a400080a900861ec433f802f002e1f3c0234001819a00bc2bb8cbd09b6380c11c80010ab5000e01280030282010a001c0cd0f6201f40068002803701cc05d823d002d000e26a855d0a9a000a00bc01700da01fc0358059003a02a40fd828f0b5e33f401980490036268200ec07f00d601640fd828f0b5e00f42bb801d243e08e47a6403d80fe01ac02c85af0b9619cc9718597051e1c940fd81a904ca1c0c00f803d06ee0f2c2a19379000d0116a0189e5014d00f603f806b00b216bc983401790260b1400b80bf197a03442e18544802f005c03f806d003e001c1e58045009e02a401e86c3000a015c006806480af04c4219931d170e02544ad8032809f01b40228007001a019403f8059009e00cc05c81310009013e16287831662034c04a404580fe003402e80ae807b17bc14480a8805b357403b4017802e007601980d700fd005e03f85af016a01a2006c017001600341f98e450cfa028a00bd093002e003472283de801f080c0074017803a002c00b800d0a790076005804e802f002c15c800b000a003400b91bf23a6028c1ef8df1003a33ec0b28f14803b00349a0800d0016001400b91bf23a6028c1ef8df11d2e058c78a4017a15600341f9847b002e35342698044803715b400f4017802e015c03040178ba6003400584d709fa13dc29d83f31666007400b400d9c8a003418c81bb07e6003402f800b005a00cc18c801b21fa4cf400f400d8016017c054800d0066132400580b30065003600580a92222049c02f909325c250b400685af0cda0ab48e1806303f600f2006c0bd007e01ec02580ad00fa0a3c081911f228600345f440df8f3e1772033c06700950376025809d001e010c65e880881b7012c007809d0061036626786d10c61017602e813500c902f605e802481a700d406940d79a46016206ac83908ee074ca01911b0f2d022e0458af281a7031c95b40bf8086159416283630256125c066802f22ca177405f82b90286368c6fa844d1bde0ef4000404381a6006402140d38066010c06980a9019a3fc401040d3815213240668051005e391401d83ed11d1010e9bc80cd006602a4264802d2262010c37786e50a0e34ac03d40438066010c8e4803e819f0b14830402186c6029402080211f11004e0098035082903363e1920d00160282010c02f001611cc0118020814b005405287250bde02440178025016e37ca065c0a9269a00fa064c07b284a02a4066807e814b0054048807f008205c406480210ba611cc03c80a50efe032c054807b00fe4fb43418679019b203401f40cb997a3ef4000c0012299029603f93130db21a249f6807a804301fc0b8802912b61dfc0198021012201e405283ed0da5032603f804102e20054048873b1f6a0084061807900522be200ac07f0082008c00a817120ea01ea009c4370025031e21780128187112c23f40c188960db205fc44b02fd029e2258fca802311a4008409588e20042029c3fb002101361628052801b003470c400f814e003c8498f88801f02a4007804d0066135489581f3012a00fa026c04d007d029e007825509b6029c3b09095007e00b404a40a7802600948498f89247212b2033c28f007d003e12a807f003e019c2b680a900f60a7c86f867f0e7642547c48e2309a60304007406784aa029c00f807f004a466c01990931f121cec3a089d90cfe1bec37580a900ce1d84240801324723f0205ec3cb012102ee0fd8076802f005c15240b7893a0042059c02d1b8102c6340866b20261ddc841400980122632007c009001d00ce0048032815f00247f040ad8012032a02ac00900a901f6004807c808f0024023400580120012055c009028d02a60048916814f002493340a58012518a051c0091a8d02860048f70813b00243f5409b8012210204cc0091729025e0048a5481230024557408f80122e72046c009125d0226004897e810b002449e407f80122a4203dc009150101e60048aba80ef002450940758012297a039c00914cd01c60048b1e80db002459e406b80122902034c00915cd01960048b4280c7002451e405d801225b202cc00913b5014600489f68097002451740438012269a020c00912a500fe00489bc807b00244e7403b8012280a01bc0091311007e0048b5300120014004877f053a007c01b8bc5132604b46de82a9002219c431792d502d2) (ReplayFast.packedGroup 4 0x16003400280030002036c06e4005800600040118f8908fa0052001c001000600648138497106a02043cf80310085000e002800302624984098800708660312001c05500ea000c050926100c9000e0008a19006600040329261047a2a4c09381f3001e19fc0438074800300440068f89002e006c391873b1f5619fc0008029009a00e414a9013210607cc11c80ce8003006c00680090066348c028803b003e00041e58017001a44843578f8905fa000c9a380128013003400b801b003a002404c401d8aca256c000800d1f12005c251801b0e7619fc7da801d0ad6177424080b72106030c11c9383243e148c00f880b0135007600083cb001a3e248d3401b801a3e2403c80910002006c0068f89002e1cec33f87230cf21c9438080a5013a032403d801f053e0afc06582bd02d2037c11c8190802300347c480010946004405e87250bde00742ee856b00ce161a00ec091001a01e40008f890037120491b92e88027014c05b81e48023005c0068011001201d2008c017001a0154004cf570009000e39d867f0e461b0439286af01a6031c01a914525d22c5469e86ff070645ec0db80e3090204dc1a5834f091a0fac36e80110c0605a4a22809e8003000c00d801d000202fc2b282c522ca0d8c066802f002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28377 : (runProg 6 (evenMask 217) (s28377,get4 s28377 0) p28377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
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
  have good : Claims4 f s28377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4352 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z880,(R Z5153 u84 84),Z880,Z880⟩,⟨(R u121 Z2126 121),Z6150,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7154 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z194,(R (R Z4757 u76 76) u84 84),Z194,Z194⟩,⟨(R u7 Z1135 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2401,Z6716,Z2401,Z2401⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z367 71),(R Z4863 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1734,(R Z5460 u91 91),Z1734,Z1734⟩,⟨Z2613,(R Z6856 u98 98),Z2613,Z2613⟩,⟨Z3789,(R Z7696 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R Z650 u93 93),Z5013,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5693,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2888 56),(R Z6990 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4486,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5197 u90 90),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u107 Z2230 107),(R Z6386 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3425,Z7224,Z3425,Z3425⟩⟩,⟨⟨Z269,(R Z4779 u76 76),Z269,Z269⟩,⟨(R u57 Z1253 57),(R Z5361 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6741,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3651,(R Z7465 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z430 65),(R Z4909 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1818,(R Z5494 u91 91),Z1818,Z1818⟩,⟨(R Z2660 u123 123),Z6888,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3837,(R (R Z7799 u98 98) u108 108),Z3837,Z3837⟩⟩,⟨⟨Z692,(R Z5066 u84 84),Z692,Z692⟩,⟨(R u7 Z1986 7),Z5748,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7055,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4584,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5233 u93 93),Z1038,Z1038⟩,⟨Z2262,(R Z6486 u52 52),Z2262,Z2262⟩,⟨Z3498,(R Z7297 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4803 u76 76) u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5392 u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2504 u128 128),Z6779,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3710,(R Z7541 u98 98),Z3710,Z3710⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4938 u90 90) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5544 u93 93),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2735,(R Z6909 u98 98),Z2735,Z2735⟩,Z3876⟩,⟨⟨Z765,(R (R Z5090 u84 84) u91 91),Z765,Z765⟩,⟨(R u71 Z2022 71),Z5838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7079,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4716,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5286,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2342 u125 125),(R (R Z6614 u98 98) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3545,Z7327,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z335 7),(R Z4838 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,(R (R Z5423 u91 91) u93 93),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6808 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3754,(R Z7607 u98 98),Z3754,Z3754⟩⟩,⟨⟨Z557,(R Z4961 u91 91),Z557,Z557⟩,⟨Z1900,Z5661,Z1900,Z1900⟩,⟨(R u126 Z2807 126),(R Z6938 u98 98),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5130 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2078,Z6026,Z2078,Z2078⟩,⟨Z3318,Z7104,Z3318,Z3318⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4376 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z897,(R Z5167 u84 84),Z897,Z897⟩,⟨Z2140,Z6273,Z2140,Z2140⟩,⟨Z3380,Z7176,Z3380,Z3380⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2425 u63 63),Z6720,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3596,Z7418,Z3596,Z3596⟩⟩,⟨⟨Z386,(R Z4881 u76 76),Z386,Z386⟩,⟨(R Z1787 u43 43),(R Z5468 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2637 u52 52),Z6864,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3806,(R (R Z7742 u28 28) u98 98),Z3806,Z3806⟩⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨Z1959,Z5700,Z1959,Z1959⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z6997 u28 28) u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4494,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5202 u90 90),Z971,Z971⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6406,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3445,Z7241,Z3445,Z3445⟩⟩,⟨⟨Z287,(R (R Z4787 u76 76) u90 90),Z287,Z287⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5367 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2463,Z6750,Z2463,Z2463⟩,⟨Z3665,(R Z7499 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z447,(R Z4914 u84 84),Z447,Z447⟩,⟨Z1823,(R Z5521 u93 93),Z1823,Z1823⟩,⟨(R Z2665 u123 123),(R Z6893 u98 98),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3858,(R Z7809 u98 98),Z3858,Z3858⟩⟩,⟨⟨Z700,(R (R (R Z5073 u84 84) u90 90) u91 91),Z700,Z700⟩,⟨(R u7 Z1993 7),Z5770,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7062,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4149 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4650,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,Z5252,Z1049,Z1049⟩,⟨Z2268,Z6514,Z2268,Z2268⟩,⟨Z3505,Z7302,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4808 u76 76) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u126 Z1546 126),(R Z5398 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),(R Z6785 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3725,(R Z7578 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4944 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5566 u93 93),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R Z782 u32 32),(R (R Z5095 u84 84) u91 91),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u56 Z2042 56),Z5858,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7087 u98 98),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,Z4224⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4736 u76 76) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5301,Z1105,Z1105⟩,⟨(R Z2347 u125 125),(R Z6638 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3563,(R Z7341 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z339 7),(R Z4843 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1674 1),(R Z5443 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6814 u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3760,Z7618,Z3760,Z3760⟩⟩,⟨⟨Z599,(R Z4969 u93 93),Z599,Z599⟩,⟨Z1919,Z5667,Z1919,Z1919⟩,⟨(R Z2821 u120 120),(R Z6942 u108 108),(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5136 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2082 u120 120),Z6049,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3323,Z7122,Z3323,Z3323⟩,(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5174 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2159 u46 46),(R Z6310 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3386,(R Z7194 u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4768 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1201 56),(R (R Z5338 u90 90) u93 93),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2429,Z6731,Z2429,Z2429⟩,⟨Z3633,Z7437,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z398 1),(R Z4889 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1791 u43 43),(R Z5482 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2643,(R Z6874 u108 108),Z2643,Z2643⟩,⟨Z3826,(R Z7754 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5049,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1972 u98 98),Z5711,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u57 Z2940 57),Z7037,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4532,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5208 u91 91) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨Z3458,(R Z7254 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z292,(R (R Z4792 u76 76) u90 90),Z292,Z292⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5374 u90 90),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6756 u98 98),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3677,(R Z7512 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z456,(R Z4921 u90 90),Z456,Z456⟩,⟨Z1831,(R Z5526 u93 93),Z1831,Z1831⟩,⟨Z2706,(R Z6897 u108 108),Z2706,Z2706⟩,⟨Z3862,(R (R Z7815 u52 52) u98 98),Z3862,Z3862⟩⟩,⟨⟨Z704,(R (R Z5078 u84 84) u90 90),Z704,Z704⟩,⟨(R u71 Z2007 71),Z5781,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7069,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5258,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6538 u28 28) u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3515,(R Z7310 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4815 u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5404 u90 90),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u57 Z2524 57),Z6794,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3733,(R Z7590 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z515 u43 43),(R Z4948 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1876,(R Z5575 u93 93),Z1876,Z1876⟩,⟨Z2761,Z6925,Z2761,Z2761⟩,Z3927⟩,⟨⟨Z799,(R (R Z5103 u84 84) u93 93),Z799,Z799⟩,⟨Z2057,Z5978,Z2057,Z2057⟩,⟨(R u126 Z3206 126),(R Z7091 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4256 u90 90) u91 91)⟩⟩,⟨⟨⟨Z163,(R Z4745 u76 76),Z163,Z163⟩,⟨Z1118,(R (R Z5315 u90 90) u91 91),Z1118,Z1118⟩,⟨(R u126 Z2384 126),(R Z6673 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,(R (R Z7360 u28 28) u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z343 7),(R Z4849 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1703 65),(R Z5448 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2587,(R Z6829 u28 28),Z2587,Z2587⟩,⟨Z3776,Z7638,Z3776,Z3776⟩⟩,⟨⟨Z609,Z4994,Z609,Z609⟩,⟨Z1923,Z5681,Z1923,Z1923⟩,⟨(R u56 Z2829 56),Z6954,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5142 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2102 57),Z6082,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,(R Z7132 u28 28),Z3337,Z3337⟩,(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5185 u84 84),Z926,Z926⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z6362 u28 28),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3413,(R Z7211 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z264,(R Z4773 u76 76),Z264,Z264⟩,⟨Z1235,(R Z5356 u90 90),Z1235,Z1235⟩,⟨(R u127 Z2435 127),Z6735,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3644,(R (R Z7449 u28 28) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z422 65),(R Z4899 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u107 Z1799 107),(R Z5488 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,⟨Z3830,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z680,(R Z5061 u84 84),Z680,Z680⟩,⟨(R Z1976 u98 98),Z5732,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2947 57),Z7042,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R Z5215 u91 91),Z1023,Z1023⟩,⟨Z2258,Z6446,Z2258,Z2258⟩,⟨Z3472,Z7278,Z3472,Z3472⟩⟩,⟨⟨Z296,(R (R Z4797 u76 76) u90 90),Z296,Z296⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5378 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2489,Z6766,Z2489,Z2489⟩,⟨Z3692,(R Z7520 u52 52),Z3692,Z3692⟩⟩,⟨⟨Z461,Z4929,Z461,Z461⟩,⟨Z1850,(R Z5534 u93 93),Z1850,Z1850⟩,⟨(R Z2716 u84 84),Z6901,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3868,(R (R Z7828 u52 52) u108 108),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5083 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),Z5823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7075,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨Z88,Z4680,Z88,Z88⟩,⟨Z1079,Z5270,Z1079,Z1079⟩,⟨Z2330,(R (R Z6562 u28 28) u52 52),Z2330,Z2330⟩,⟨Z3525,(R Z7316 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4820 u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1644 96),(R Z5413 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2542 121),Z6801,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7594 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z550,(R Z4956 u91 91),Z550,Z550⟩,⟨Z1894,Z5656,Z1894,Z1894⟩,⟨(R Z2770 u125 125),Z6932,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z3977 u76 76) u84 84)⟩,⟨⟨Z811,(R (R Z5109 u84 84) u93 93),Z811,Z811⟩,⟨Z2069,Z6002,Z2069,Z2069⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7100,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1126,(R (R Z5320 u90 90) u91 91),Z1126,Z1126⟩,⟨(R u126 Z2391 126),(R Z6702 u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,Z7400,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z363 71),(R Z4857 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1724,(R Z5454 u91 91),Z1724,Z1724⟩,⟨Z2608,(R Z6837 u52 52),Z2608,Z2608⟩,⟨Z3783,(R Z7647 u28 28),Z3783,Z3783⟩⟩,⟨⟨Z632,Z5000,Z632,Z632⟩,⟨Z1931,Z5687,Z1931,Z1931⟩,⟨Z2863,(R Z6967 u108 108),Z2863,Z2863⟩,(R Z4020 u76 76)⟩,⟨⟨Z873,(R Z5149 u84 84),Z873,Z873⟩,⟨(R u121 Z2119 121),Z6118,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7146 u98 98),Z3353,Z3353⟩,(R Z4340 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4354 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5155 u84 84),Z882,Z882⟩,⟨(R u121 Z2128 121),(R Z6162 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5328 u90 90) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2403,Z6717,Z2403,Z2403⟩,⟨Z3593,(R Z7413 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z368 71),(R Z4866 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1735,(R Z5465 u91 91),Z1735,Z1735⟩,⟨Z2630,(R Z6857 u98 98),Z2630,Z2630⟩,⟨Z3801,(R Z7707 u98 98),Z3801,Z3801⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5014,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5694,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6993 u28 28) u98 98),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5198 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u107 Z2233 107),(R Z6394 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3427,(R Z7225 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z270,(R Z4782 u76 76),Z270,Z270⟩,⟨(R u57 Z1254 57),(R Z5363 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2454,Z6743,Z2454,Z2454⟩,⟨Z3653,(R Z7470 u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z431 65),(R Z4910 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1819,(R Z5499 u91 91),Z1819,Z1819⟩,⟨(R Z2661 u123 123),Z6889,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3839,(R (R Z7801 u52 52) u98 98),Z3839,Z3839⟩⟩,⟨⟨Z693,(R Z5067 u84 84),Z693,Z693⟩,⟨(R u7 Z1987 7),Z5766,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7058 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4624,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,Z5248,Z1041,Z1041⟩,⟨(R Z2264 u43 43),(R Z6494 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3500,(R Z7299 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4805 u76 76) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5393 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6780,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3712,(R (R Z7542 u98 98) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4940 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5549 u93 93),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6911,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3877⟩,⟨⟨Z771,(R (R Z5091 u84 84) u91 91),Z771,Z771⟩,⟨(R u71 Z2023 71),Z5845,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7082,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5290,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2344 u125 125),(R (R Z6622 u52 52) u98 98),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3546,(R Z7328 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z336 7),(R Z4839 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),(R (R Z5424 u91 91) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6810 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3756,(R (R Z7608 u98 98) u108 108),Z3756,Z3756⟩⟩,⟨⟨Z559,(R Z4962 u91 91),Z559,Z559⟩,⟨Z1905,Z5664,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z6939,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5131 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2079 u120 120),Z6029,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,Z7107,Z3319,Z3319⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4392 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5168 u84 84),Z909,Z909⟩,⟨Z2145,(R Z6286 u52 52),Z2145,Z2145⟩,⟨Z3382,(R Z7178 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4763 u76 76) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R Z5334 u90 90) u93 93),Z1182,Z1182⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6723 u98 98),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3613,(R Z7419 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z387,(R Z4883 u76 76),Z387,Z387⟩,⟨Z1788,(R Z5469 u91 91),Z1788,Z1788⟩,⟨(R Z2638 u52 52),(R Z6865 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3809,(R (R Z7743 u28 28) u98 98),Z3809,Z3809⟩⟩,⟨⟨Z657,Z5034,Z657,Z657⟩,⟨Z1965,Z5703,Z1965,Z1965⟩,⟨(R u57 Z2935 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5203 u90 90),Z973,Z973⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6409 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3451,Z7243,Z3451,Z3451⟩⟩,⟨⟨Z288,(R (R Z4788 u76 76) u90 90),Z288,Z288⟩,⟨(R Z1312 u28 28),(R Z5368 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2472,Z6751,Z2472,Z2472⟩,⟨Z3670,(R Z7502 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z450,(R Z4915 u84 84),Z450,Z450⟩,⟨Z1825,(R Z5522 u93 93),Z1825,Z1825⟩,⟨Z2694,Z6894,Z2694,Z2694⟩,⟨Z3859,(R (R Z7810 u52 52) u98 98),Z3859,Z3859⟩⟩,⟨⟨Z701,(R (R (R Z5074 u84 84) u90 90) u93 93),Z701,Z701⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7063,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,Z5253,Z1056,Z1056⟩,⟨Z2295,(R Z6518 u108 108),Z2295,Z2295⟩,⟨Z3506,(R Z7303 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4809 u76 76) u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5399 u90 90),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u57 Z2512 57),Z6787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3726,(R Z7584 u108 108),Z3726,Z3726⟩⟩,⟨⟨Z493,(R Z4945 u90 90),Z493,Z493⟩,⟨Z1871,(R Z5567 u93 93),Z1871,Z1871⟩,⟨Z2748,Z6920,Z2748,Z2748⟩,Z3898⟩,⟨⟨(R Z783 u32 32),(R (R Z5096 u84 84) u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u56 Z2044 56),Z5954,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7088,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4228⟩⟩,⟨⟨⟨Z141,(R (R Z4737 u76 76) u93 93),Z141,Z141⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R u126 Z2377 126),(R Z6646 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7357 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z340 7),(R Z4844 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),(R Z5444 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6815,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3762,(R Z7619 u108 108),Z3762,Z3762⟩⟩,⟨⟨Z602,(R Z4971 u93 93),Z602,Z602⟩,⟨Z1920,Z5668,Z1920,Z1920⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5138 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z3326,Z7123,Z3326,Z3326⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4416 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u90 90),(R Z5176 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2161 u46 46),Z6350,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3388,(R Z7198 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z247,(R (R Z4769 u76 76) u91 91),Z247,Z247⟩,⟨(R Z1203 u32 32),(R Z5352 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u127 Z2430 127),Z6732,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3635,Z7439,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z415 65),(R Z4890 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1794,(R Z5483 u91 91),Z1794,Z1794⟩,⟨Z2645,(R Z6876 u52 52),Z2645,Z2645⟩,⟨Z3827,(R (R Z7757 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5052,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1973 u98 98),Z5712,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u57 Z2941 57),Z7038,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z993 u52 52),(R Z5210 u91 91),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2255,Z6430,Z2255,Z2255⟩,⟨Z3469,(R Z7266 u98 98),Z3469,Z3469⟩⟩,⟨⟨Z293,(R (R Z4793 u76 76) u90 90),Z293,Z293⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5375 u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6760 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3689,(R Z7514 u98 98),Z3689,Z3689⟩⟩,⟨⟨Z458,(R Z4922 u91 91),Z458,Z458⟩,⟨Z1833,(R Z5527 u93 93),Z1833,Z1833⟩,⟨(R Z2713 u120 120),Z6898,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3863,(R (R Z7817 u52 52) u98 98),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5080 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2010 71),Z5784,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7071,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5261,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3517,(R Z7312 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4816 u76 76) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5406 u90 90),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4950 u90 90),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1879,(R Z5582 u93 93),Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z6926,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3966⟩,⟨⟨(R u96 Z800 96),(R (R Z5104 u84 84) u93 93),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z2058,Z5986,Z2058,Z2058⟩,⟨(R u126 Z3207 126),Z7096,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨Z164,(R Z4746 u76 76),Z164,Z164⟩,⟨Z1123,(R (R Z5316 u90 90) u91 91),Z1123,Z1123⟩,⟨(R u126 Z2386 126),(R Z6682 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R (R Z7375 u52 52) u98 98),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z344 7),(R Z4852 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1704 65),(R Z5449 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,(R Z6831 u98 98),Z2590,Z2590⟩,⟨Z3778,(R Z7639 u108 108),Z3778,Z3778⟩⟩,⟨⟨Z615,Z4995,Z615,Z615⟩,⟨Z1924,Z5682,Z1924,Z1924⟩,⟨(R u56 Z2832 56),(R Z6955 u108 108),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4010 u76 76)⟩,⟨⟨Z864,(R Z5143 u84 84),Z864,Z864⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6094 u52 52),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3339,(R (R Z7133 u28 28) u108 108),Z3339,Z3339⟩,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R Z5188 u84 84),Z932,Z932⟩,⟨(R Z2187 u98 98),(R Z6370 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3415,(R Z7217 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z266,(R Z4774 u76 76),Z266,Z266⟩,⟨(R u57 Z1239 57),(R Z5357 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2438 107),Z6737,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3645,(R (R Z7451 u28 28) u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z424 65),(R Z4904 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u107 Z1805 107),(R Z5489 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2652,Z6885,Z2652,Z2652⟩,⟨Z3831,(R (R Z7766 u28 28) u52 52),Z3831,Z3831⟩⟩,⟨⟨Z683,(R Z5062 u84 84),Z683,Z683⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7043 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5216 u91 91),Z1025,Z1025⟩,⟨Z2259,Z6450,Z2259,Z2259⟩,⟨Z3475,(R Z7283 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z297,(R (R (R Z4799 u76 76) u91 91) u93 93),Z297,Z297⟩,⟨Z1464,(R Z5380 u90 90),Z1464,Z1464⟩,⟨Z2495,Z6768,Z2495,Z2495⟩,⟨Z3696,(R Z7525 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z462,Z4931,Z462,Z462⟩,⟨Z1851,(R Z5535 u93 93),Z1851,Z1851⟩,⟨(R (R Z2717 u84 84) u120 120),Z6903,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3873,(R Z7835 u52 52),Z3873,Z3873⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5084 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z7076,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4688,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5271,Z1082,Z1082⟩,⟨Z2332,(R Z6566 u28 28),Z2332,Z2332⟩,⟨Z3530,(R Z7318 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4821 u76 76) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1646 96),(R (R Z5419 u91 91) u93 93),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2544 121),(R Z6802 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3750,(R (R Z7595 u28 28) u52 52),Z3750,Z3750⟩⟩,⟨⟨Z551,(R Z4958 u91 91),Z551,Z551⟩,⟨Z1895,Z5657,Z1895,Z1895⟩,⟨(R Z2771 u125 125),Z6933,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5113 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2071,Z6010,Z2071,Z2071⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7101,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4753 u76 76) u84 84) u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1127,(R (R Z5321 u90 90) u91 91),Z1127,Z1127⟩,⟨(R u126 Z2393 126),(R Z6710 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3577,(R Z7403 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z364 71),(R Z4860 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1726,(R Z5456 u91 91),Z1726,Z1726⟩,⟨(R Z2610 u98 98),(R Z6843 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3784,(R (R Z7650 u28 28) u52 52),Z3784,Z3784⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5006,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1937,Z5688,Z1937,Z1937⟩,⟨(R u127 Z2865 127),(R Z6978 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4021 u76 76)⟩,⟨⟨Z875,(R Z5150 u84 84),Z875,Z875⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6126,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3355,(R Z7147 u98 98),Z3355,Z3355⟩,(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4356 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z5165 u84 84),Z884,Z884⟩,⟨Z2136,Z6166,Z2136,Z2136⟩,⟨Z3375,(R Z7163 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4760 u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6718,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3594,(R Z7415 u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z369 71),(R Z4877 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1738,(R Z5466 u91 91),Z1738,Z1738⟩,⟨Z2632,(R Z6858 u98 98),Z2632,Z2632⟩,⟨Z3803,(R (R Z7708 u98 98) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z652,Z5015,Z652,Z652⟩,⟨Z1952,Z5696,Z1952,Z1952⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6995 u28 28),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5200 u90 90),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6398,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3430,Z7227,Z3430,Z3430⟩⟩,⟨⟨Z284,(R (R (R Z4784 u76 76) u90 90) u91 91),Z284,Z284⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5365 u90 90),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨Z2459,(R Z6744 u108 108),Z2459,Z2459⟩,⟨Z3661,(R Z7491 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z436,(R Z4911 u84 84),Z436,Z436⟩,⟨Z1820,(R Z5501 u91 91),Z1820,Z1820⟩,⟨(R Z2663 u123 123),Z6890,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3840,(R (R Z7806 u52 52) u98 98),Z3840,Z3840⟩⟩,⟨⟨Z696,(R Z5068 u84 84),Z696,Z696⟩,⟨(R u7 Z1990 7),Z5768,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7060 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4636,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z5250,Z1044,Z1044⟩,⟨(R Z2266 u43 43),(R Z6502 u98 98),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3501,Z7300,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4806 u76 76) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5395 u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6782,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3713,(R Z7557 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4941 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1867 u98 98),(R Z5560 u93 93),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6912,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3878⟩,⟨⟨(R Z779 u32 32),(R (R Z5092 u84 84) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2030,Z5848,Z2030,Z2030⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7083,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5292,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2345 u125 125),(R Z6626 u98 98),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3547,(R Z7330 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z337 7),(R Z4841 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),(R (R Z5425 u91 91) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z6811,Z2556,Z2556⟩,⟨Z3757,Z7613,Z3757,Z3757⟩⟩,⟨⟨Z561,(R Z4964 u91 91),Z561,Z561⟩,⟨Z1908,Z5665,Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z6940,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5132 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2080 u120 120),Z6030,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3321,Z7112,Z3321,Z3321⟩,(R Z4296 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4394 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5170 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2151,Z6294,Z2151,Z2151⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4764 u76 76) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1183,(R (R Z5335 u90 90) u93 93),Z1183,Z1183⟩,⟨(R (R Z2427 u43 43) u63 63),Z6725,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3620,Z7420,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z389 1),(R Z4884 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1789 u43 43),(R Z5471 u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2640,(R Z6867 u52 52),Z2640,Z2640⟩,⟨Z3823,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3823,Z3823⟩⟩,⟨⟨Z663,Z5040,Z663,Z663⟩,⟨Z1966,Z5709,Z1966,Z1966⟩,⟨(R u57 Z2936 57),(R Z7000 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4508,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5204 u90 90),Z976,Z976⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6410 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3454,(R Z7244 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z289,(R (R Z4789 u76 76) u90 90),Z289,Z289⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5369 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6753,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3672,(R Z7508 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z452,(R Z4916 u84 84),Z452,Z452⟩,⟨Z1827,(R Z5524 u93 93),Z1827,Z1827⟩,⟨Z2695,Z6895,Z2695,Z2695⟩,⟨Z3860,(R (R Z7812 u98 98) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z702,(R (R Z5076 u84 84) u90 90),Z702,Z702⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7064 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5254,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2310,(R Z6526 u52 52),Z2310,Z2310⟩,⟨Z3509,Z7307,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4811 u76 76) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5401 u90 90),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u57 Z2515 57),Z6788,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3727,(R Z7586 u52 52),Z3727,Z3727⟩⟩,⟨⟨Z499,(R Z4946 u90 90),Z499,Z499⟩,⟨Z1873,(R Z5568 u93 93),Z1873,Z1873⟩,⟨Z2757,(R Z6922 u28 28),Z2757,Z2757⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z784 u32 32),(R (R Z5097 u84 84) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u56 Z2047 56),Z5970,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3204 126),Z7089,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4248⟩⟩,⟨⟨⟨Z161,(R Z4739 u76 76),Z161,Z161⟩,⟨Z1112,Z5308,Z1112,Z1112⟩,⟨(R u126 Z2380 126),Z6650,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R (R Z7358 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z341 7),(R Z4845 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1700 65),(R Z5446 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),(R Z6816 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3763,(R Z7623 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z605,(R Z4977 u93 93),Z605,Z605⟩,⟨Z1921,Z5670,Z1921,Z1921⟩,⟨(R u56 Z2826 56),(R Z6951 u98 98),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u65 Z853 65),(R Z5140 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z6058,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,(R Z7124 u108 108),Z3331,Z3331⟩,(R (R Z4316 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4469,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5178 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2162 u46 46),Z6354,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3390,Z7203,Z3390,Z3390⟩⟩,⟨⟨Z261,(R (R Z4770 u76 76) u93 93),Z261,Z261⟩,⟨(R u96 Z1222 96),(R Z5353 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2432 107),Z6733,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3641,(R Z7440 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z418 65),(R Z4892 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u107 Z1796 107),(R Z5484 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2646,Z6877,Z2646,Z2646⟩,⟨Z3828,(R (R Z7759 u28 28) u108 108),Z3828,Z3828⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5057 u84 84) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R u57 Z2945 57),Z7039,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4560,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5212 u91 91),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2256,(R Z6434 u108 108),Z2256,Z2256⟩,⟨Z3470,(R Z7267 u98 98),Z3470,Z3470⟩⟩,⟨⟨Z294,(R (R Z4794 u76 76) u90 90),Z294,Z294⟩,⟨(R Z1365 u28 28),(R Z5376 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2482,Z6764,Z2482,Z2482⟩,⟨Z3690,Z7517,Z3690,Z3690⟩⟩,⟨⟨Z459,(R Z4923 u93 93),Z459,Z459⟩,⟨Z1836,(R Z5528 u93 93),Z1836,Z1836⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6899 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3864,(R Z7823 u108 108),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5081 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2012 71),Z5817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3519,Z7314,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4818 u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5408 u90 90),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u121 Z2538 121),(R Z6796 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3738,(R Z7592 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z547,(R Z4954 u91 91),Z547,Z547⟩,⟨Z1888,Z5653,Z1888,Z1888⟩,⟨(R Z2767 u125 125),Z6927,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u96 Z804 96),(R (R Z5105 u84 84) u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2061,(R Z5990 u28 28),Z2061,Z2061⟩,⟨(R u126 Z3208 126),(R Z7097 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z4749 u76 76),Z165,Z165⟩,⟨Z1124,(R (R Z5317 u90 90) u91 91),Z1124,Z1124⟩,⟨(R u126 Z2388 126),(R (R Z6694 u52 52) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,Z7378,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z361 71),(R Z4853 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1718,(R Z5450 u91 91),Z1718,Z1718⟩,⟨Z2599,Z6834,Z2599,Z2599⟩,⟨Z3780,(R Z7641 u52 52),Z3780,Z3780⟩⟩,⟨⟨Z618,Z4996,Z618,Z618⟩,⟨Z1925,Z5683,Z1925,Z1925⟩,⟨(R Z2851 u63 63),(R Z6957 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4012 u76 76)⟩,⟨⟨Z866,(R Z5144 u84 84),Z866,Z866⟩,⟨(R u121 Z2115 121),Z6098,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z7134 u28 28),Z3351,Z3351⟩,(R Z4332 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4475,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5193 u90 90) u91 91),Z938,Z938⟩,⟨(R (R Z2188 u98 98) u108 108),Z6374,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3422,Z7222,Z3422,Z3422⟩⟩,⟨⟨Z267,(R Z4777 u76 76),Z267,Z267⟩,⟨(R u57 Z1242 57),(R Z5358 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6738 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3647,(R Z7463 u98 98),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4905 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u107 Z1808 107),(R Z5490 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6886,Z2655,Z2655⟩,⟨Z3833,(R (R Z7768 u28 28) u52 52),Z3833,Z3833⟩⟩,⟨⟨Z685,(R Z5063 u84 84),Z685,Z685⟩,⟨(R u7 Z1981 7),Z5736,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7049 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4576,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,(R Z5220 u91 91),Z1028,Z1028⟩,⟨Z2260,(R Z6462 u98 98),Z2260,Z2260⟩,⟨Z3491,Z7293,Z3491,Z3491⟩⟩,⟨⟨Z298,(R (R Z4801 u76 76) u91 91),Z298,Z298⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5390 u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6771 u98 98),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3707,(R (R Z7529 u28 28) u52 52),Z3707,Z3707⟩⟩,⟨⟨Z473,Z4935,Z473,Z473⟩,⟨Z1854,(R Z5540 u93 93),Z1854,Z1854⟩,⟨(R (R Z2718 u84 84) u120 120),Z6905,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3874,(R (R Z7844 u52 52) u108 108),Z3874,Z3874⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5086 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,Z7077,Z3071,Z3071⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5272,Z1088,Z1088⟩,⟨Z2334,(R Z6602 u98 98),Z2334,Z2334⟩,⟨Z3531,(R Z7322 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4822 u76 76) u93 93),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u96 Z1649 96),(R (R Z5420 u91 91) u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2547 121),(R Z6804 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3752,(R Z7596 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z553,(R Z4959 u91 91),Z553,Z553⟩,⟨Z1897,Z5658,Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6935,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5127 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2074,(R Z6014 u108 108),Z2074,Z2074⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7102,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,(R (R Z5322 u90 90) u91 91),Z1128,Z1128⟩,⟨(R u126 Z2394 126),Z6713,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3579,Z7406,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z365 71),(R Z4861 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1729,(R Z5457 u91 91),Z1729,Z1729⟩,⟨(R Z2611 u98 98),(R (R Z6844 u28 28) u108 108),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3786,(R (R Z7665 u52 52) u98 98),Z3786,Z3786⟩⟩,⟨⟨(R Z647 u79 79),Z5007,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5689,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z6980 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4022 u76 76)⟩,⟨⟨Z877,(R Z5151 u84 84),Z877,Z877⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6130 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3357,(R (R Z7148 u98 98) u108 108),Z3357,Z3357⟩,(R Z4344 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4364 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R Z5166 u84 84),Z887,Z887⟩,⟨Z2138,Z6245,Z2138,Z2138⟩,⟨Z3376,Z7164,Z3376,Z3376⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4761 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2423 u43 43),Z6719,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3595,Z7417,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z370 71),(R Z4878 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1765,(R Z5467 u91 91),Z1765,Z1765⟩,⟨(R Z2635 u52 52),(R (R Z6859 u98 98) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,(R Z7723 u108 108),Z3805,Z3805⟩⟩,⟨⟨Z653,Z5016,Z653,Z653⟩,⟨Z1954,Z5698,Z1954,Z1954⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6996 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5201 u90 90),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6402,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3441,(R Z7240 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z285,(R (R (R Z4785 u76 76) u90 90) u93 93),Z285,Z285⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5366 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2461,Z6749,Z2461,Z2461⟩,⟨Z3663,(R Z7497 u108 108),Z3663,Z3663⟩⟩,⟨⟨Z440,(R Z4913 u84 84),Z440,Z440⟩,⟨Z1822,(R Z5504 u91 91),Z1822,Z1822⟩,⟨(R Z2664 u123 123),(R Z6891 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3854,(R (R Z7808 u98 98) u108 108),Z3854,Z3854⟩⟩,⟨⟨Z699,(R Z5071 u84 84),Z699,Z699⟩,⟨(R u7 Z1992 7),Z5769,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7061,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z5251,Z1046,Z1046⟩,⟨(R Z2267 u43 43),Z6506,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3503,Z7301,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4807 u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5397 u90 90),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2507,(R Z6783 u28 28),Z2507,Z2507⟩,⟨Z3715,(R Z7568 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R Z491 u90 90),(R Z4942 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5564 u93 93),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6918,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3879⟩,⟨⟨Z780,(R (R Z5094 u84 84) u91 91),Z780,Z780⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,⟨(R (R (R Z3118 u108 108) u123 123) u128 128),Z7084,(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,Z4216⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4735 u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨(R Z2346 u125 125),Z6634,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3550,(R Z7333 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z338 7),(R Z4842 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),(R (R Z5429 u91 91) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6813,Z2560,Z2560⟩,⟨Z3759,(R Z7614 u108 108),Z3759,Z3759⟩⟩,⟨⟨Z564,(R Z4967 u93 93),Z564,Z564⟩,⟨Z1911,Z5666,Z1911,Z1911⟩,⟨(R u126 Z2818 126),Z6941,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z5134 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2081 u120 120),Z6046,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3322,(R Z7120 u98 98),Z3322,Z3322⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4396 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5172 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2157 u46 46),Z6306,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3385,(R Z7192 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4766 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1195 56),(R (R Z5336 u90 90) u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2428 107),Z6726,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3632,(R Z7436 u98 98),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z392 1),(R Z4887 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1790 u43 43),(R Z5481 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2642,Z6869,Z2642,Z2642⟩,⟨Z3824,(R (R Z7752 u28 28) u52 52),Z3824,Z3824⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5042,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1971 u98 98),Z5710,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u57 Z2939 57),(R Z7023 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5206 u90 90),Z982,Z982⟩,⟨Z2253,(R Z6418 u98 98),Z2253,Z2253⟩,⟨Z3456,(R (R Z7253 u28 28) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z290,(R (R Z4791 u76 76) u90 90),Z290,Z290⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5371 u90 90),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6754 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3675,(R Z7510 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z453,(R Z4919 u84 84),Z453,Z453⟩,⟨Z1829,(R Z5525 u93 93),Z1829,Z1829⟩,⟨Z2700,Z6896,Z2700,Z2700⟩,⟨Z3861,(R (R (R Z7813 u52 52) u98 98) u108 108),Z3861,Z3861⟩⟩,⟨⟨Z703,(R (R Z5077 u84 84) u90 90),Z703,Z703⟩,⟨(R u7 Z1997 7),Z5777,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7068,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1072 u87 87),Z5256,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6530,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3512,Z7309,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4814 u76 76) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5403 u90 90),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u57 Z2518 57),(R Z6789 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3729,(R (R Z7589 u28 28) u98 98),Z3729,Z3729⟩⟩,⟨⟨Z514,(R Z4947 u90 90),Z514,Z514⟩,⟨Z1874,(R Z5570 u93 93),Z1874,Z1874⟩,⟨Z2758,(R Z6924 u98 98),Z2758,Z2758⟩,(R Z3914 u91 91)⟩,⟨⟨(R u96 Z798 96),(R (R Z5100 u84 84) u91 91),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z2052,Z5974,Z2052,Z2052⟩,⟨(R u126 Z3205 126),Z7090,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4253 u90 90) u91 91)⟩⟩,⟨⟨⟨Z162,(R Z4743 u76 76),Z162,Z162⟩,⟨Z1114,(R (R (R Z5313 u90 90) u91 91) u93 93),Z1114,Z1114⟩,⟨(R u126 Z2382 126),(R Z6666 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,(R Z7359 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z342 7),(R Z4847 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1701 65),(R Z5447 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6818,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3775,Z7637,Z3775,Z3775⟩⟩,⟨⟨Z606,Z4992,Z606,Z606⟩,⟨Z1922,Z5680,Z1922,Z1922⟩,⟨(R u56 Z2828 56),Z6953,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5141 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2100 57),Z6074,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3335,(R Z7131 u28 28),Z3335,Z3335⟩,(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4470,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5181 u84 84),Z917,Z917⟩,⟨(R (R Z2183 u98 98) u108 108),Z6358,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3412,Z7204,Z3412,Z3412⟩⟩,⟨⟨Z263,(R Z4772 u76 76),Z263,Z263⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5355 u90 90),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6734,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3642,(R Z7448 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z421 65),(R Z4896 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1797,(R Z5486 u91 91),Z1797,Z1797⟩,⟨Z2649,(R (R Z6879 u52 52) u108 108),Z2649,Z2649⟩,⟨Z3829,(R (R Z7761 u28 28) u52 52),Z3829,Z3829⟩⟩,⟨⟨Z679,(R (R Z5058 u84 84) u91 91),Z679,Z679⟩,⟨(R Z1975 u98 98),Z5730,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u57 Z2946 57),Z7040,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4092⟩⟩,⟨⟨⟨Z35,Z4562,Z35,Z35⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5214 u91 91),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2257,(R Z6442 u52 52),Z2257,Z2257⟩,⟨Z3471,(R Z7274 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z295,(R (R Z4795 u76 76) u90 90),Z295,Z295⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5377 u90 90),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2484,Z6765,Z2484,Z2484⟩,⟨Z3691,(R Z7518 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z460,Z4927,Z460,Z460⟩,⟨(R Z1844 u52 52),(R Z5530 u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6900,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3866,(R Z7825 u52 52),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5082 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R Z7074 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4676,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5269,Z1077,Z1077⟩,⟨Z2325,(R (R Z6554 u28 28) u108 108),Z2325,Z2325⟩,⟨Z3521,Z7315,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4819 u76 76) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1643 96),(R Z5410 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2541 121),(R Z6798 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R (R Z7593 u28 28) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z548,(R Z4955 u91 91),Z548,Z548⟩,⟨Z1893,Z5655,Z1893,Z1893⟩,⟨(R Z2769 u125 125),(R Z6928 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5108 u84 84) u93 93),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z2067,(R Z5998 u98 98),Z2067,Z2067⟩,⟨(R u126 Z3209 126),(R Z7099 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4751 u76 76) u84 84),Z166,Z166⟩,⟨Z1125,(R (R Z5319 u90 90) u91 91),Z1125,Z1125⟩,⟨(R u126 Z2390 126),(R Z6698 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3574,Z7398,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z362 71),(R Z4854 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1723,(R Z5452 u91 91),Z1723,Z1723⟩,⟨(R Z2607 u98 98),(R Z6835 u108 108),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3782,(R Z7646 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z621,Z4997,Z621,Z621⟩,⟨Z1928,Z5685,Z1928,Z1928⟩,⟨(R u127 Z2862 127),(R Z6961 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4018 u76 76)⟩,⟨⟨Z868,(R Z5146 u84 84),Z868,Z868⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7145 u98 98),Z3352,Z3352⟩,(R Z4338 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4476,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R Z5196 u90 90),Z940,Z940⟩,⟨(R u107 Z2226 107),Z6382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,(R Z7223 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z268,(R Z4778 u76 76),Z268,Z268⟩,⟨(R u57 Z1248 57),(R Z5359 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2441 127),(R Z6740 u98 98),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3649,(R (R Z7464 u98 98) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4906 u84 84) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1814,(R Z5492 u91 91),Z1814,Z1814⟩,⟨Z2658,Z6887,Z2658,Z2658⟩,⟨Z3835,(R Z7798 u98 98),Z3835,Z3835⟩⟩,⟨⟨Z689,(R Z5065 u84 84),Z689,Z689⟩,⟨(R u7 Z1984 7),Z5738,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z7054,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R Z5223 u93 93),Z1032,Z1032⟩,⟨Z2261,Z6466,Z2261,Z2261⟩,⟨Z3495,Z7294,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4802 u76 76) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5391 u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6774,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3708,(R Z7530 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4937 u90 90) u91 91),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1863,(R Z5543 u93 93),Z1863,Z1863⟩,⟨Z2719,Z6906,Z2719,Z2719⟩,Z3875⟩,⟨⟨Z758,(R (R (R Z5088 u84 84) u91 91) u93 93),Z758,Z758⟩,⟨(R u71 Z2021 71),Z5833,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7078 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4704,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5275,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2336,(R Z6610 u98 98),Z2336,Z2336⟩,⟨Z3534,(R Z7324 u98 98),Z3534,Z3534⟩⟩,⟨⟨Z334,(R (R Z4824 u76 76) u93 93),Z334,Z334⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5421 u91 91) u93 93),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 Z2548 121),Z6807,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3753,(R Z7605 u98 98),Z3753,Z3753⟩⟩,⟨⟨Z555,(R Z4960 u91 91),Z555,Z555⟩,⟨Z1899,Z5659,Z1899,Z1899⟩,⟨(R u126 Z2806 126),(R Z6936 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5128 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2077 u120 120),(R Z6022 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3317,(R Z7103 u108 108),Z3317,Z3317⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4756 u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5323 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2396,Z6715,Z2396,Z2396⟩,⟨Z3589,(R Z7407 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z366 71),(R Z4862 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1730,(R Z5458 u91 91),Z1730,Z1730⟩,⟨(R Z2612 u98 98),(R (R Z6846 u28 28) u52 52),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3787,(R (R Z7695 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z5010,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5691,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z6988 u108 108),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,(R Z4024 u76 76)⟩,⟨⟨Z879,(R Z5152 u84 84),Z879,Z879⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6142,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3359,Z7153,Z3359,Z3359⟩,(R Z4348 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28377 ok28377)
