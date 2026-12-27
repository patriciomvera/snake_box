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
private def s25561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286634520) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 1053952271081603124) (lf 127005875364007) (lf 127005875364007)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490133) (lf 127555698245674) (lf 3490133) (lf 3490133))) (node (node (lf 1138699) (lf 126450683035672) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 8412616119798322495546) (lf 11879702695) (lf 11879702695)) (node (lf 15504007367) (lf 6493992581253686394892) (lf 15504007367) (lf 15504007367)) (lf 85771235328024)) (node (node (lf 12013707411) (lf 918828887084204072) (lf 12013707411) (lf 12013707411)) (node (lf 1432179320012783646) (lf 8634103163766457532500) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 2007253) (lf 936830092259754004) (lf 2007253) (lf 2007253)) (lf 900814492802809900)) (node (node (lf 121506840682651) (lf 1026915279751774252) (lf 121506840682651) (lf 121506840682651)) (node (lf 15638012041) (lf 134702523793446) (lf 15638012041) (lf 15638012041)) (node (lf 3178785) (lf 747685504979615776) (lf 3178785) (lf 3178785)) (lf 109960491696200))) (node (node (node (lf 1204359) (lf 1116987273641295896) (lf 1204359) (lf 1204359)) (node (lf 32438613270563) (lf 125351037190196) (lf 32438613270563) (lf 32438613270563)) (node (lf 1558295504352788506) (lf 6494019600652427411464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375461) (lf 127556637884486) (lf 3375461) (lf 3375461))) (node (node (lf 81000834017446539126980612) (lf 918820090991149084) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 9150611983537613340730) (lf 12550856883) (lf 12550856883)) (node (lf 199018786078794) (lf 127555697999884) (lf 199018786078794) (lf 199018786078794)) (lf 9328918552)) (node (node (lf 117108525670547) (lf 136347495333928) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 1117021358502264928) (lf 1728707) (lf 1728707)) (node (lf 1941725) (lf 747680007421476886) (lf 1941725) (lf 1941725)) (lf 112159514787892)) (node (node (lf 2080595991) (lf 900814489514475564) (lf 2080595991) (lf 2080595991)) (node (lf 182524098199564) (lf 16443572286) (lf 182524098199564) (lf 182524098199564)) (node (lf 3244331) (lf 765702100767555620) (lf 3244331) (lf 3244331)) (lf 1026937272333533268))) (node (node (node (lf 2483200005) (lf 100061598367768) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 837769592691966006) (lf 1417261) (lf 1417261)) (node (lf 15504023779) (lf 127552476348424) (lf 15504023779) (lf 15504023779)) (node (lf 3375473) (lf 127557308186704) (lf 3375473) (lf 3375473))) (node (node (lf 1433745) (lf 1035913683047710748) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 1035937872303833160) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 7453178241490100633620) (lf 1925351) (lf 1925351)) (lf 85771235835932)) (node (node (lf 13745439023113) (lf 109957605818408) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369576581) (lf 134705744773128) (lf 15369576581) (lf 15369576581)) (node (lf 3260681) (lf 7305631313796454940698) (lf 3260681) (lf 3260681)) (lf 128652189450292)) (node (node (lf 12013838499) (lf 9150539918246993887276) (lf 12013838499) (lf 12013838499)) (node (lf 53331750412361) (lf 5534689829625983565832) (lf 53331750412361) (lf 53331750412361)) (node (lf 3522869) (lf 891802890870964260) (lf 3522869) (lf 3522869)) (lf 136348770959450))) (node (node (node (lf 1122439) (lf 1026930672914726936) (lf 1122439) (lf 1122439)) (node (lf 103915460010125) (lf 8486457137089800208438) (lf 103915460010125) (lf 103915460010125)) (node (lf 15369789605) (lf 6051207673089068548108) (lf 15369789605) (lf 15369789605)) (lf 3506553)) (node (node (lf 10805715085) (lf 9150503880653881835548) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 1053954470105006156) (lf 102816351084699) (lf 102816351084699)) (node (lf 679987) (lf 6272640663966070390804) (lf 679987) (lf 679987)) (lf 112155286634507)) (node (node (lf 85232590957989897410068490) (lf 6443188264) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503777987) (lf 1103472079396962336) (lf 15503777987) (lf 15503777987)) (node (lf 3227925) (lf 909828290133966874) (lf 3227925) (lf 3227925)) (lf 918836587893719098)) (node (node (lf 88255274378863047984037892) (lf 100062001020980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 7305586267904576503816) (lf 1728707) (lf 1728707)) (node (lf 3260743) (lf 127555698212902) (lf 3260743) (lf 3260743)) (lf 1117021359509012586)))) (node (node (node (node (lf 548869) (lf 125351036780568) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 112156629106740) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66526426865689) (lf 7305649318299359805448) (lf 66526426865689) (lf 66526426865689)) (node (lf 3359067) (lf 127555698294832) (lf 3359067) (lf 3359067))) (node (node (lf 614411) (lf 128649974775832) (lf 614411) (lf 614411)) (node (lf 1433767) (lf 918836584605384762) (lf 1433767) (lf 1433767)) (node (lf 1044962122311188646) (lf 1044925282898968588) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 9060122648)) (node (node (lf 14161207443) (lf 1026915279751708712) (lf 14161207443) (lf 14161207443)) (node (lf 12685090977) (lf 125351037239386) (lf 12685090977) (lf 12685090977)) (node (lf 2039929) (lf 828747003898052630) (lf 2039929) (lf 2039929)) (lf 94567328858156)) (node (node (lf 103914654638229) (lf 7379517379178834346028) (lf 103914654638229) (lf 103914654638229)) (node (lf 50033081294923) (lf 1103496269055787046) (lf 50033081294923) (lf 50033081294923)) (node (lf 3309861) (lf 891800691847708704) (lf 3309861) (lf 3309861)) (lf 1117002668079775816))) (node (node (node (lf 1335435) (lf 112155286732824) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 125351037239348) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510263619740) (lf 1044931879700398088) (lf 121510263619740) (lf 121510263619740)) (node (lf 3506533) (lf 127557308973136) (lf 3506533) (lf 3506533))) (node (node (lf 112710479093893) (lf 1026906483658653724) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 918844281186779208) (lf 12550824083) (lf 12550824083)) (node (lf 15906726059) (lf 127552744783884) (lf 15906726059) (lf 15906726059)) (lf 128651921014808)) (node (node (lf 116558702747794) (lf 954863182198259752) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235342531) (lf 1103463281693196296) (lf 15235342531) (lf 15235342531)) (node (lf 3187075) (lf 792716003695263766) (lf 3187075) (lf 3187075)) (lf 6040223755)) (node (node (lf 53328528777241) (lf 8633977040986658373676) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758980237) (lf 127557308424272) (lf 13758980237) (lf 13758980237)) (node (lf 3391789) (lf 1044928583044513828) (lf 3391789) (lf 3391789)) (lf 1053958870366240852))) (node (node (node (lf 1122437) (lf 900822184887795736) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 900819987072614454) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772475619) (lf 6051198665889813790732) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 1187857) (lf 7822239228152575868956) (lf 1187857) (lf 1187857)) (node (lf 101167352135846) (lf 1035937872303882312) (lf 101167352135846) (lf 101167352135846)) (node (lf 3014736) (lf 828750302298767380) (lf 3014736) (lf 3014736)) (lf 1116978477548142603)) (node (node (lf 48929945346057) (lf 954875276826345512) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369674885) (lf 1103490769752735756) (lf 15369674885) (lf 15369674885)) (node (lf 3195149) (lf 6272631660065350516762) (lf 3195149) (lf 3195149)) (lf 837769595577647158)) (node (node (lf 15235080355) (lf 1116987273641672748) (lf 15235080355) (lf 15235080355)) (node (lf 6510223433) (lf 6124985639985762959368) (lf 6510223433) (lf 6510223433)) (node (lf 3440955) (lf 1044949473765752868) (lf 3440955) (lf 3440955)) (lf 126450683084811))) (node (node (node (lf 1122313) (lf 112156629106712) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 1026920777310224438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003074085041039229092) (lf 6051225687487578062860) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375485)) (node (node (lf 11879456905) (lf 9150539909450900865052) (lf 11879456905) (lf 11879456905)) (node (lf 846779546229620890) (lf 1117004865827766348) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2007219) (lf 7305658332095684329492) (lf 2007219) (lf 2007219)) (lf 9328869416)) (node (node (lf 837755303000948874) (lf 126450683084840) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 44535120453641) (lf 134700912541728) (lf 44535120453641) (lf 44535120453641)) (node (lf 3277079) (lf 7453376403172240179226) (lf 3277079) (lf 3277079)) (lf 102263910252602)) (node (node (lf 125355869642914) (lf 1116992771199516724) (lf 125355869642914) (lf 125355869642914)) (node (lf 12544308436063486623764) (lf 6125012661583527231496) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490121) (lf 1044943976341749798) (lf 3490121) (lf 3490121)) (lf 85765396856856)))) (node (node (node (node (lf 548883) (lf 94561490010136) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1117004865827602484) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426767385) (lf 1044925282630533128) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490139) (lf 1044943977012838448) (lf 3490139) (lf 3490139))) (node (node (lf 1663115) (lf 1117018059967332376) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 954865382027067450) (lf 11879702701) (lf 11879702701)) (node (lf 136904835899593) (lf 7453250294686092181516) (lf 136904835899593) (lf 136904835899593)) (lf 102263909990424)) (node (node (lf 1220629) (lf 109955995041832) (lf 1220629) (lf 1220629)) (node (lf 12617973920) (lf 1035953265466703962) (lf 12617973920) (lf 12617973920)) (node (lf 206716307144792) (lf 7305631311597431685142) (lf 206716307144792) (lf 206716307144792)) (lf 1053936877918584843)) (node (node (lf 8117288054694580748428) (lf 8412535047308448284716) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112163810721930) (lf 134705745051690) (lf 112163810721930) (lf 112163810721930)) (node (lf 3260711) (lf 6272640672762163413028) (lf 3260711) (lf 3260711)) (lf 1035940071326973963))) (node (node (node (lf 1597603) (lf 125351036878872) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 1035953265466703924) (lf 129205167038635) (lf 129205167038635)) (node (lf 193520556703776) (lf 127555697967112) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424615) (lf 127556636950590) (lf 3424615) (lf 3424615))) (node (node (lf 7527046280383705464964) (lf 6862963500321660567580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716796102272647188) (lf 954873078205808712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1062978719843958954) (lf 6124994653782087483412) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 136348770959384)) (node (node (lf 1237015) (lf 1035927976698888232) (lf 1237015) (lf 1237015)) (node (lf 15369576643) (lf 1103475376321282056) (lf 15369576643) (lf 15369576643)) (node (lf 3318163) (lf 891795195497594902) (lf 3318163) (lf 3318163)) (lf 9328918580)) (node (node (lf 10805813393) (lf 918828888426643500) (lf 10805813393) (lf 10805813393)) (node (lf 130306155323533) (lf 5682227753418909384712) (lf 130306155323533) (lf 130306155323533)) (node (lf 3178801) (lf 7674638258362913259556) (lf 3178801) (lf 3178801)) (lf 9328918618))) (node (node (node (lf 11074183301) (lf 102261024309272) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510409228) (lf 7822338321638029361206) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15772442787) (lf 828743704692031500) (lf 15772442787) (lf 15772442787)) (lf 3424627)) (node (node (lf 5435957261) (lf 7379535384781250838556) (lf 5435957261) (lf 5435957261)) (node (lf 100617260679318) (lf 9150611991234194735176) (lf 100617260679318) (lf 100617260679318)) (node (lf 24696717360) (lf 720657310145576980) (lf 24696717360) (lf 24696717360)) (lf 94567328481320)) (node (node (lf 48930482233353) (lf 1053954470104891432) (lf 48930482233353) (lf 48930482233353)) (node (lf 1026937276696379524) (lf 1103478675661520916) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 3162383) (lf 738675007189975066) (lf 3162383) (lf 3162383)) (lf 100061598367755)) (node (node (lf 1351717) (lf 1116987273641721900) (lf 1351717) (lf 1351717)) (node (lf 114912656949392) (lf 666607515802435592) (lf 114912656949392) (lf 114912656949392)) (node (lf 3244351) (lf 7305703377987562766374) (lf 3244351) (lf 3244351)) (lf 136348502524000))) (node (node (node (lf 79791760605864921497911300) (lf 1117004865827602456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1053942375477149750) (lf 1433647) (lf 1433647)) (node (lf 13208400238163494748198) (lf 7305604284502109274124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473789)) (node (node (lf 14027202705) (lf 1116978477548699676) (lf 14027202705) (lf 14027202705)) (node (lf 12685107357) (lf 116554675732564) (lf 12685107357) (lf 12685107357)) (node (lf 134155586912434) (lf 828759098391920660) (lf 134155586912434) (lf 134155586912434)) (lf 126452897726504)) (node (node (lf 18143888236557) (lf 1117019159478976552) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477229061658451976) (lf 134702523777060) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 3522841) (lf 6125057710773940551712) (lf 3522841) (lf 3522841)) (lf 1035930178205564986)) (node (node (lf 125355869642884) (lf 1035930175722176564) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916693) (lf 6051252706886319079432) (lf 14295916693) (lf 14295916693)) (node (lf 3490125) (lf 127554489614374) (lf 3490125) (lf 3490125)) (lf 1026906483658555416)))) (node (node (node (node (lf 1138821) (lf 94564040146968) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508168) (lf 1035944469373550644) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 190221619183690) (lf 7453232278088559411208) (lf 190221619183690) (lf 190221619183690)) (node (lf 3440993) (lf 12348751934) (lf 3440993) (lf 3440993))) (node (node (lf 42334217674757) (lf 85765396955164) (lf 42334217674757) (lf 42334217674757)) (node (lf 3691421747) (lf 1116994970223067194) (lf 3691421747) (lf 3691421747)) (node (lf 1117020816129425608) (lf 792710506137124876) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 116557561364504)) (node (node (lf 46732801155093) (lf 6442876968) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 1035953265466703968) (lf 1597507) (lf 1597507)) (node (lf 3113076) (lf 7305649325995941199894) (lf 3113076) (lf 3113076)) (lf 102263641554996)) (node (node (lf 8117414157133615890572) (lf 8412553061706957799468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1679437) (lf 134701986283568) (lf 1679437) (lf 1679437)) (node (lf 3424553) (lf 7305658340891777351716) (lf 3424553) (lf 3424553)) (lf 116557292978260))) (node (node (node (lf 1409359877) (lf 837769590141796376) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 1117019159478976564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6913040483) (lf 1044943974328483848) (lf 6913040483) (lf 6913040483)) (node (lf 3441003) (lf 936857580050448454) (lf 3441003) (lf 3441003))) (node (node (lf 647215) (lf 819740897712701468) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 8634031099575349706824) (lf 34638307581975) (lf 34638307581975)) (node (lf 15906676941) (lf 675621312126959636) (lf 15906676941) (lf 15906676941)) (lf 819740903416971292)) (node (node (lf 10256632915856606773254) (lf 954865381221548072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15369609417) (lf 1103490769484300296) (lf 15369609417) (lf 15369609417)) (node (lf 3514795) (lf 127553415872534) (lf 3514795) (lf 3514795)) (lf 126452897726516)) (node (node (lf 2885984291) (lf 954857685445673004) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 6272523563778688778248) (lf 5436465227) (lf 5436465227)) (node (lf 3391797) (lf 909828290805055524) (lf 3391797) (lf 3391797)) (lf 126453166162010))) (node (node (node (lf 73735) (lf 918844280247222296) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 9150503894947532996662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1603345245797105700) (lf 7674512144379207122956) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3408249)) (node (node (lf 3288604689) (lf 900805693421453340) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 8486457149184428113996) (lf 34638576050203) (lf 34638576050203)) (node (lf 974931) (lf 828752501322055700) (lf 974931) (lf 974931)) (lf 100064618266664)) (node (node (lf 50031738724379) (lf 1026937269984591912) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027628456416746422278) (lf 134705744887830) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 3293455) (lf 1044926383350136858) (lf 3293455) (lf 3293455)) (lf 1026920779659116598)) (node (node (lf 55528357437477) (lf 900819985864507444) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107603027) (lf 6051207670890045292552) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)) (lf 1053967664244621323))) (node (node (node (lf 900799099506311300) (lf 1053958868151468056) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 9150620988537844842550) (lf 3154468903) (lf 3154468903)) (node (lf 128108608643239) (lf 6125039685380314759180) (lf 128108608643239) (lf 128108608643239)) (lf 9059893259)) (node (node (lf 1812111379) (lf 94561490010152) (lf 1812111379) (lf 1812111379)) (node (lf 34638576148527) (lf 1035944469373648980) (lf 34638576148527) (lf 34638576148527)) (node (lf 958549) (lf 101165002588180) (lf 958549) (lf 958549)) (lf 136348770959400)) (node (node (lf 1279038238836817932) (lf 918828887084269612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 128107132035271) (lf 134705745002532) (lf 128107132035271) (lf 128107132035271)) (node (lf 3293467) (lf 738678305724858400) (lf 3293467) (lf 3293467)) (lf 1116994970222805003)) (node (node (lf 88859811084653856798556166) (lf 109957203165236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728663) (lf 7305631303900850290696) (lf 1728663) (lf 1728663)) (node (lf 3375445) (lf 1044931881982099498) (lf 3375445) (lf 3375445)) (lf 3489988632))))) (node (node (node (node (node (lf 90117) (lf 116553870016536) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1117002666804314164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53332287332377) (lf 6493992579054663139336) (lf 53332287332377) (lf 53332287332377)) (node (lf 3539285) (lf 7674737340853250474026) (lf 3539285) (lf 3539285))) (node (node (lf 106507) (lf 136347495645208) (lf 106507) (lf 106507)) (node (lf 1450159) (lf 8486403096093294919738) (lf 1450159) (lf 1450159)) (node (lf 15504007335) (lf 828752500785184780) (lf 15504007335) (lf 15504007335)) (lf 9060024344)) (node (node (lf 14161191059) (lf 954857684640038952) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 9150611997831264501844) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 8121147495) (lf 1044949472692011028) (lf 8121147495) (lf 8121147495)) (lf 918828887084204043)) (node (node (lf 86322065875085) (lf 1035922479140732972) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107132035209) (lf 134701314981926) (lf 128107132035209) (lf 128107132035209)) (node (lf 3244321) (lf 7305703374689027883040) (lf 3244321) (lf 3244321)) (lf 1026930675532202056))) (node (node (node (lf 1335431) (lf 100059182432280) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 126450683035700) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832804045) (lf 765686709349597192) (lf 14832804045) (lf 14832804045)) (node (lf 3391845) (lf 936859785516154954) (lf 3391845) (lf 3391845))) (node (node (lf 95118293082253) (lf 954848888546983964) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 9150620990736868098106) (lf 12282388643) (lf 12282388643)) (node (lf 199018786078762) (lf 7674737324360576057356) (lf 199018786078762) (lf 199018786078762)) (lf 125353386082328)) (node (node (lf 117108525670533) (lf 837769590141796392) (lf 117108525670533) (lf 117108525670533)) (node (lf 1859779) (lf 9150621013826612281444) (lf 1859779) (lf 1859779)) (node (lf 1941693) (lf 6494019608349008805910) (lf 1941693) (lf 1941693)) (lf 116557292929076)) (node (node (lf 4228112411) (lf 900814489917128748) (lf 4228112411) (lf 4228112411)) (node (lf 182524299550732) (lf 134705745281094) (lf 182524299550732) (lf 182524299550732)) (node (lf 3260715) (lf 7305676355290286866468) (lf 3260715) (lf 3260715)) (lf 1026937272601968724))) (node (node (node (lf 9463472261) (lf 100062001020952) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8412553067204515938358) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772459235) (lf 5534689831825006821388) (lf 15772459235) (lf 15772459235)) (lf 3408241)) (node (node (lf 1433739) (lf 1053928081825628188) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 1053952271081750600) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925295) (lf 693635712381304852) (lf 1925295) (lf 1925295)) (lf 1026906486007955484)) (node (node (lf 48929945346069) (lf 1026930672914726952) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369674957) (lf 666609718516678668) (lf 15369674957) (lf 15369674957)) (node (lf 3293449) (lf 7453205266386399789082) (lf 3293449) (lf 3293449)) (lf 136348502523956)) (node (node (lf 15235063971) (lf 94564443177004) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 5682263782215928414216) (lf 53331750395977) (lf 53331750395977)) (node (lf 3359031) (lf 7674737337554715590692) (lf 3359031) (lf 3359031)) (lf 125353386082400))) (node (node (node (lf 1237127) (lf 1035937872303685656) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 8634031089679745056822) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906709733) (lf 6272568601973985820684) (lf 15906709733) (lf 15906709733)) (lf 3539321)) (node (node (lf 11879456909) (lf 954848889352650780) (lf 11879456909) (lf 11879456909)) (node (lf 103366643826858) (lf 1117004865827717196) (lf 103366643826858) (lf 103366643826858)) (node (lf 13651122103079349665842) (lf 6494001592850987663380) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 116557292929064)) (node (node (lf 102814874558611) (lf 125351037190184) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035937878814244998) (lf 1103473178908606496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3162391) (lf 936849887898239002) (lf 3162391) (lf 3162391)) (lf 954865384644313146)) (node (node (lf 125905692565667) (lf 1026920777309929524) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728659) (lf 675614716802023432) (lf 1728659) (lf 1728659)) (node (lf 3293511) (lf 91265371193382) (lf 3293511) (lf 3293511)) (lf 1117021359777448042)))) (node (node (node (node (lf 155659) (lf 126450682626072) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 1026932871938015284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769417) (lf 7453223270889304653832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391835) (lf 891809487940730928) (lf 3391835) (lf 3391835))) (node (node (lf 1155211) (lf 136347495694360) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 918836585008037946) (lf 1450033) (lf 1450033)) (node (lf 136904835916005) (lf 828753600296828940) (lf 136904835916005) (lf 136904835916005)) (lf 9328558104)) (node (node (lf 12013756563) (lf 1035922479140667432) (lf 12013756563) (lf 12013756563)) (node (lf 12685025441) (lf 126450683084890) (lf 12685025441) (lf 12685025441)) (node (lf 1693419988264583256) (lf 7305604289999667413014) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94567060471852)) (node (node (lf 103914654638221) (lf 7822239236948668891180) (lf 103914654638221) (lf 103914654638221)) (node (lf 50032947060803) (lf 134701315194918) (lf 50032947060803) (lf 50032947060803)) (node (lf 3162407) (lf 7674737335355692335136) (lf 3162407) (lf 3162407)) (lf 1026932874287022156))) (node (node (node (lf 1597579) (lf 116553870114840) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 126450683084852) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287299617) (lf 891813890416492552) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539301) (lf 15570763864) (lf 3539301) (lf 3539301))) (node (node (lf 112711552966797) (lf 1035913683047612444) (lf 112711552966797) (lf 112711552966797)) (node (lf 837769598262853778) (lf 8412634141893413404744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15772442827) (lf 5682272796012252938260) (lf 15772442827) (lf 15772442827)) (lf 128652189450264)) (node (node (lf 116558232961156) (lf 100061598367784) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 1103469878763061256) (lf 14161633475) (lf 14161633475)) (node (lf 3195139) (lf 936849887629803542) (lf 3195139) (lf 3195139)) (lf 9328869428)) (node (node (lf 10625473221738958618640) (lf 9150485875051465343020) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14832771277) (lf 134705745363024) (lf 14832771277) (lf 14832771277)) (node (lf 3440941) (lf 828759099465662500) (lf 3440941) (lf 3440941)) (lf 1117009264881107028))) (node (node (node (lf 10000375941) (lf 918836583665713176) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458404) (lf 900819987475267638) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15504007363) (lf 6124985642184786214924) (lf 15504007363) (lf 15504007363)) (lf 3506545)) (node (node (lf 1140957193) (lf 819740900531290140) (lf 1140957193) (lf 1140957193)) (node (lf 101167352135830) (lf 1053952271081799752) (lf 101167352135830) (lf 101167352135830)) (node (lf 3014704) (lf 720657308400746516) (lf 3014704) (lf 3014704)) (lf 1116978478823964700)) (node (node (lf 18143619751945) (lf 112156629106728) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276964864194) (lf 134705744805900) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 3244301) (lf 6493992588950267789338) (lf 3244301) (lf 3244301)) (lf 900819990092513334)) (node (node (lf 12013887651) (lf 1026915279752134700) (lf 12013887651) (lf 12013887651)) (node (lf 101553310987325458780586000) (lf 6272559592575707807752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3506491) (lf 127554355396644) (lf 3506491) (lf 3506491)) (lf 126453166162016))) (node (node (node (lf 40134926082057) (lf 1026932871938015256) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709976289488486540) (lf 1116992771199811638) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1892455) (lf 6125012663782550487052) (lf 1892455) (lf 1892455)) (lf 3391869)) (node (node (lf 14026940553) (lf 85768350154780) (lf 14026940553) (lf 14026940553)) (node (lf 102816283967642) (lf 8486529206778466173004) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795)) (lf 9060483112)) (node (node (lf 102264984453258) (lf 128649974775848) (lf 102264984453258) (lf 102264984453258)) (node (lf 48933166964745) (lf 134705744969760) (lf 48933166964745) (lf 48933166964745)) (node (lf 3293463) (lf 7674737332057157451802) (lf 3293463) (lf 3293463)) (lf 102263641866298)) (node (node (lf 1026915284114751620) (lf 900822184887795764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531287650685304852) (lf 6493947543058389352456) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3375437) (lf 909818390100131878) (lf 3375437) (lf 3375437)) (lf 819740897712504856)))) (node (node (node (node (lf 548899) (lf 819749693805658136) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 116554273030196) (lf 26940786647049) (lf 26940786647049)) (node (lf 12691792317210304249880) (lf 6494001586253917896712) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3318163) (lf 936845485422542896) (lf 3318163) (lf 3318163))) (node (node (lf 1155085) (lf 1117019159478976536) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 9150539925943575281722) (lf 11879686289) (lf 11879686289)) (node (lf 1117020816129425608) (lf 765688908372852748) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 109960223064088)) (node (node (lf 29139004465171) (lf 112155286732840) (lf 29139004465171) (lf 29139004465171)) (node (lf 12617908384) (lf 1117018059967332442) (lf 12617908384) (lf 12617908384)) (node (lf 16712106216) (lf 720658409657204758) (lf 16712106216) (lf 16712106216)) (lf 1116987274916986924)) (node (node (lf 8117414157133615939732) (lf 8633895976193365557292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128656552321162) (lf 1103490772168654896) (lf 128656552321162) (lf 128656552321162)) (node (lf 3309863) (lf 6494001601647080685604) (lf 3309863) (lf 3309863)) (lf 1053954470104891403))) (node (node (node (lf 7158066364012550996100) (lf 126450682724376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1053967664244621364) (lf 129205167055019) (lf 129205167055019)) (node (lf 1585320401054597152) (lf 891787497708175368) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457383) (lf 936859778536783934) (lf 3457383) (lf 3457383))) (node (node (lf 7527046286980976582794) (lf 7822194192156302082076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387172460461588500) (lf 954873078608461896) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15906726117) (lf 6272568606372032331796) (lf 15906726117) (lf 15906726117)) (lf 774704907143184412)) (node (node (lf 84022336846697872777953286) (lf 1053942375476805672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14295867587) (lf 1103478674856214536) (lf 14295867587) (lf 14295867587)) (node (lf 3350935) (lf 1044943975268007958) (lf 3350935) (lf 3350935)) (lf 125353386082356)) (node (node (lf 10805805200) (lf 8412634126500250615852) (lf 10805805200) (lf 10805805200)) (node (lf 14832738445) (lf 5903588682303826657288) (lf 14832738445) (lf 14832738445)) (node (lf 3211569) (lf 792723700276658212) (lf 3211569) (lf 3211569)) (lf 125351037190155))) (node (node (node (lf 1220741) (lf 1026922976333217816) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 918834385582129206) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634112179769926238370) (lf 666609714825691148) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473779)) (node (node (lf 2214731785) (lf 837755298638151708) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 9150639012831959007304) (lf 16711622839) (lf 16711622839)) (node (lf 958563) (lf 6125057704176870785044) (lf 958563) (lf 958563)) (lf 9060122664)) (node (node (lf 10330320810210796666888) (lf 1117004865827602472) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1026937276964814980) (lf 1103490770289606676) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535)) (lf 100064886997046)) (node (node (lf 29139809902627) (lf 9150611975841031946284) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027423888) (lf 7674512142180183867400) (lf 14027423888) (lf 14027423888)) (node (lf 3277119) (lf 792724799788285990) (lf 3277119) (lf 3277119)) (lf 136347495694347))) (node (node (node (lf 79791760605869319544422404) (lf 116554675683352) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719403) (lf 1116992771199860790) (lf 3288719403) (lf 3288719403)) (node (lf 1612353544697462822) (lf 7453178237092054122508) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3506557)) (node (node (lf 7674638256168252833928) (lf 9150611967044938924060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548461) (lf 1026937269984641108) (lf 1548461) (lf 1548461)) (node (lf 2007157) (lf 792714904183635988) (lf 2007157) (lf 2007157)) (lf 126450682626059)) (node (node (lf 15944730714125) (lf 1117021358502264872) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027399367) (lf 1103490771363348516) (lf 14027399367) (lf 14027399367)) (node (lf 3195163) (lf 6493992592248802672672) (lf 3195163) (lf 3195163)) (lf 1053944574500093963)) (node (node (lf 1368103) (lf 1116994970222805044) (lf 1368103) (lf 1368103)) (node (lf 14832803989) (lf 6125039683181291503624) (lf 14832803989) (lf 14832803989)) (node (lf 3539277) (lf 7453277332776530870314) (lf 3539277) (lf 3539277)) (lf 1035913683047514136)))) (node (node (node (node (lf 1204357) (lf 94564442800152) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 1053958868151468084) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 190221619183642) (lf 7674593206973476683784) (lf 190221619183642) (lf 190221619183642)) (node (lf 3490145) (lf 15570763838) (lf 3490145) (lf 3490145))) (node (node (lf 42334217805837) (lf 819740897712603164) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1026922976333529146) (lf 3959857203) (lf 3959857203)) (node (lf 136355080093896) (lf 1044931879968833548) (lf 136355080093896) (lf 136355080093896)) (lf 9060433944)) (node (node (lf 46732801187861) (lf 125351036878888) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033746499) (lf 1053967664244621408) (lf 5033746499) (lf 5033746499)) (node (lf 2007277) (lf 738672808166719510) (lf 2007277) (lf 2007277)) (lf 102263909990452)) (node (node (lf 2214846491) (lf 9150422824656682041388) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 134705745100848) (lf 44535388921869) (lf 44535388921869)) (node (lf 3457321) (lf 747687704002871332) (lf 3457321) (lf 3457321)) (lf 116557561413716))) (node (node (node (lf 2483101701) (lf 900819985864507416) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695816810634) (lf 1117021358502264884) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7181475939) (lf 909801897425715208) (lf 7181475939) (lf 7181475939)) (node (lf 3457387) (lf 1044949476047454278) (lf 3457387) (lf 3457387))) (node (node (lf 81605370723245044590002182) (lf 900805692213329948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161703) (lf 9150539933640156676168) (lf 65425170161703) (lf 65425170161703)) (node (lf 15906676909) (lf 675621313871790100) (lf 15906676909) (lf 15906676909)) (lf 837755301926486044)) (node (node (lf 12282159251) (lf 102261024309288) (lf 12282159251) (lf 12282159251)) (node (lf 13758963845) (lf 1103492968507588616) (lf 13758963845) (lf 13758963845)) (node (lf 3178761) (lf 6051252716781923729434) (lf 3178761) (lf 3178761)) (lf 126450682724363)) (node (node (lf 2886000675) (lf 8412670155297269645356) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 6493884492663606050824) (lf 5436465223) (lf 5436465223)) (node (lf 3424565) (lf 936849888569327652) (lf 3424565) (lf 3424565)) (lf 128652189450330))) (node (node (node (lf 188423) (lf 954873077803057176) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 954863182601158710) (lf 97318390243469) (lf 97318390243469)) (node (lf 195720855199780) (lf 666609716570521612) (lf 195720855199780) (lf 195720855199780)) (lf 3424633)) (node (node (lf 5436088337) (lf 900805693824106524) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814629418) (lf 8634031101774372962380) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 974899) (lf 738671706910261268) (lf 974899) (lf 974899)) (lf 100059182333963)) (node (node (lf 50031738740763) (lf 1035944469373550632) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 1103472078994309146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3326223) (lf 828755800259641370) (lf 3326223) (lf 3326223)) (lf 1053942375476805643)) (node (node (lf 55528894308389) (lf 918834384642424884) (lf 55528894308389) (lf 55528894308389)) (node (lf 1745107) (lf 6124994647185017716744) (lf 1745107) (lf 1745107)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439)) (lf 1117018061242564708))) (node (node (node (lf 900799099506311300) (lf 1117009263874179096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 7822320309438543102010) (lf 4228243499) (lf 4228243499)) (node (lf 15638257863) (lf 7305631306099873546252) (lf 15638257863) (lf 15638257863)) (lf 9060024331)) (node (node (lf 1812127763) (lf 819749693805658152) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148511) (lf 1053958868151566420) (lf 34638576148511) (lf 34638576148511)) (node (lf 958517) (lf 81369766543380) (lf 958517) (lf 958517)) (lf 94561490010123)) (node (node (lf 1279039888305586188) (lf 954857684640104492) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 128106595147913) (lf 1103475378334548006) (lf 128106595147913) (lf 128106595147913)) (node (lf 3440925) (lf 6494001599448057430048) (lf 3440925) (lf 3440925)) (lf 1116994971498381370)) (node (node (lf 88859811120682653817520134) (lf 109957605818420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630359) (lf 7453205256490795139080) (lf 1630359) (lf 1630359)) (node (lf 3391829) (lf 909828291207708714) (lf 3391829) (lf 3391829)) (lf 100059182333976))))) (node (node (node (node (node (lf 155653) (lf 6040125464) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 954875276826345524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526426865737) (lf 828752500516749320) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178841) (lf 7674755355251759988778) (lf 3178841) (lf 3178841))) (node (node (lf 221195) (lf 125351037239320) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 8633977048683239768122) (lf 11745452199) (lf 11745452199)) (node (lf 127008828350631) (lf 7674584201973245181964) (lf 127008828350631) (lf 127008828350631)) (lf 9328459800)) (node (node (lf 10403111059) (lf 94564040146984) (lf 10403111059) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 9150621005030519259220) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8121147447) (lf 127553281654804) (lf 8121147447) (lf 8121147447)) (lf 918828891312324652)) (node (node (lf 121506572230797) (lf 1053936877918650412) (lf 121506572230797) (lf 121506572230797)) (node (lf 1044949476249747592) (lf 1103490771497566246) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089)) (lf 1035937874518523976))) (node (node (node (lf 1597575) (lf 102258474123288) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 128649974726708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832803997) (lf 828759097586614280) (lf 14832803997) (lf 14832803997)) (node (lf 3424613) (lf 127556906319946) (lf 3424613) (lf 3424613))) (node (node (lf 112710479126669) (lf 85767947091996) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282388627) (lf 9150639005135377612858) (lf 12282388627) (lf 12282388627)) (node (lf 199018785882154) (lf 891789697939456012) (lf 199018785882154) (lf 199018785882154)) (lf 125353654517784)) (node (node (lf 85771907383428) (lf 900819985864507432) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624729795) (lf 9150639029324633423974) (lf 13624729795) (lf 13624729795)) (node (lf 1810621) (lf 828755799991205910) (lf 1810621) (lf 1810621)) (lf 116557561364532)) (node (node (lf 4228112407) (lf 8412616112101741101100) (lf 4228112407) (lf 4228112407)) (node (lf 14027432139) (lf 134705745313866) (lf 14027432139) (lf 14027432139)) (node (lf 3309867) (lf 7674611236765148987428) (lf 3309867) (lf 3309867)) (lf 1035944471588290644))) (node (node (node (lf 10000343173) (lf 1026920777309929496) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 7527172402059630149686) (lf 26941055131661) (lf 26941055131661)) (node (lf 15369789635) (lf 5682263784414951669772) (lf 15369789635) (lf 15369789635)) (lf 3441009)) (node (node (lf 1433735) (lf 1116978477548339228) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 1117002666804461640) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892527) (lf 6051252713483388846100) (lf 1892527) (lf 1892527)) (lf 1053928084040663068)) (node (node (lf 18143619768329) (lf 1053952271081603112) (lf 18143619768329) (lf 18143619768329)) (node (lf 14295867525) (lf 1103463281961631756) (lf 14295867525) (lf 14295867525)) (node (lf 3326217) (lf 720660608680460314) (lf 3326217) (lf 3326217)) (lf 136347495333899)) (node (node (lf 11476983971) (lf 1026915279752085548) (lf 11476983971) (lf 11476983971)) (node (lf 5436448841) (lf 5903624711100845686792) (lf 5436448841) (lf 5436448841)) (node (lf 3424567) (lf 891802892078989348) (lf 3424567) (lf 3424567)) (lf 125353654517856))) (node (node (node (lf 1368199) (lf 1053952271081603096) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 9150539923744552026166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638241445) (lf 6493929530858903093260) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 14026940557) (lf 8412670146501176623132) (lf 14026940557) (lf 14026940557)) (node (lf 103366643826842) (lf 1026932871938179148) (lf 103366643826842) (lf 103366643826842)) (node (lf 2007267) (lf 828753600833699860) (lf 2007267) (lf 2007267)) (lf 116557561364520)) (node (node (lf 85772310036618) (lf 136347495645224) (lf 85772310036618) (lf 85772310036618)) (node (lf 1646665) (lf 134702523744288) (lf 1646665) (lf 1646665)) (node (lf 3211543) (lf 101165405241370) (lf 3211543) (lf 3211543)) (lf 954865384912748602)) (node (node (lf 125905692565637) (lf 1035927976698888244) (lf 125905692565637) (lf 125905692565637)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663)) (lf 85764591550488)))) (node (node (node (node (lf 548875) (lf 128649974317080) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 1035940071326974004) (lf 26940786663461) (lf 26940786663461)) (node (lf 53332287234073) (lf 7674584199774221926408) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440987) (lf 7674737344151785357360) (lf 3440987) (lf 3440987))) (node (node (lf 1269899) (lf 1035953265466703896) (lf 1269899) (lf 1269899)) (node (lf 3288703017) (lf 9150503897146556252218) (lf 3288703017) (lf 3288703017)) (node (lf 128108608659657) (lf 747674509863337996) (lf 128108608659657) (lf 128108608659657)) (lf 100064618266648)) (node (node (lf 14161240211) (lf 1116987273641295912) (lf 14161240211) (lf 14161240211)) (node (lf 12416589985) (lf 128649974775898) (lf 12416589985) (lf 12416589985)) (node (lf 206716307161204) (lf 6051252714582900473878) (lf 206716307161204) (lf 206716307161204)) (lf 94567328907308)) (node (node (lf 121506840682637) (lf 819749696221659180) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979623499) (lf 134705745018918) (lf 58829979623499) (lf 58829979623499)) (node (lf 3211559) (lf 1044949473497317408) (lf 3211559) (lf 3211559)) (lf 1026932871938015243))) (node (node (node (lf 1335443) (lf 6040223768) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 128649974775860) (lf 102815948431523) (lf 102815948431523)) (node (lf 193520556769360) (lf 936849886690279432) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359079) (lf 936857579513495614) (lf 3359079) (lf 3359079))) (node (node (lf 6346382602072256233604) (lf 1116978477548240924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387172460461703204) (lf 8486421118188385828936) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772442795) (lf 5903633724897170210836) (lf 15772442795) (lf 15772442795)) (lf 136348502523928)) (node (node (lf 954848892909928580) (lf 100062001020968) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 1103472077786349576) (lf 15235375299) (lf 15235375299)) (node (lf 3252619) (lf 101165136805910) (lf 3252619) (lf 3252619)) (lf 9060483124)) (node (node (lf 87046200935750735069642768) (lf 7822338316140471222316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15906513101) (lf 16443572312) (lf 15906513101) (lf 15906513101)) (node (lf 3457325) (lf 792723698531827748) (lf 3457325) (lf 3457325)) (lf 1117009263874179083))) (node (node (node (lf 11074117765) (lf 954865381221548056) (lf 11074117765) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 8412616117599299239990) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15504007331) (lf 6272559594774731063308) (lf 15504007331) (lf 15504007331)) (lf 3359091)) (node (node (lf 2214731789) (lf 8412535038512355262492) (lf 2214731789) (lf 2214731789)) (node (lf 828762948696850582) (lf 1117002666804510792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 24696717360) (lf 7305631310497920057364) (lf 24696717360) (lf 24696717360)) (lf 94567060045864)) (node (node (lf 48930482233365) (lf 1026932871938015272) (lf 48930482233365) (lf 48930482233365)) (node (lf 954875284611940484) (lf 1103472078591655956) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 3260685) (lf 828752501724708890) (lf 3260685) (lf 3260685)) (lf 954863185621057590)) (node (node (lf 15235113123) (lf 1035922479141093420) (lf 15235113123) (lf 15235113123)) (node (lf 14027423944) (lf 6493920521460625080328) (lf 14027423944) (lf 14027423944)) (node (lf 3522875) (lf 828755801064947750) (lf 3522875) (lf 3522875)) (lf 128651921014880))) (node (node (node (lf 79790579942186610048679940) (lf 1035940071326973976) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709974640019669132) (lf 1026920777310273590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1612353544697692230) (lf 828747003226963980) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3416479)) (node (node (lf 11879587985) (lf 1026906483659063324) (lf 11879587985) (lf 11879587985)) (node (lf 1548475) (lf 8634103159368411021388) (lf 1548475) (lf 1548475)) (node (lf 1859763) (lf 747678907909849108) (lf 1859763) (lf 1859763)) (lf 9328918568)) (node (node (lf 1286173) (lf 136347495694376) (lf 1286173) (lf 1286173)) (node (lf 48933703852041) (lf 1103473179177041956) (lf 48933703852041) (lf 48933703852041)) (node (lf 3326231) (lf 7674755346455666966554) (lf 3326231) (lf 3326231)) (lf 102263910301754)) (node (node (lf 125355399856260) (lf 918836583665713204) (lf 125355399856260) (lf 125355399856260)) (node (lf 1531287650886656020) (lf 828747002958528520) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3440973) (lf 936839987864404006) (lf 3440973) (lf 3440973)) (lf 900805692213133336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306286616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 116554675683380) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12691900403601361141784) (lf 828753600028393480) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3375457) (lf 1044949474571059248) (lf 3375457) (lf 3375457))) (node (node (lf 24740957921293) (lf 1117021358502264856) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318457409680) (lf 102261024571450) (lf 97318457409680) (lf 97318457409680)) (node (lf 136355080093924) (lf 1044928581433901068) (lf 136355080093924) (lf 136355080093924)) (lf 109960491499544)) (node (node (lf 29139004497941) (lf 116553870114856) (lf 29139004497941) (lf 29139004497941)) (node (lf 12349472928) (lf 1117019159478976602) (lf 12349472928) (lf 12349472928)) (node (lf 16712106168) (lf 6272631657866327261206) (lf 16712106168) (lf 16712106168)) (lf 100064618266676)) (node (node (lf 8117414157133615939724) (lf 9150404810258172526636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053954476615417994) (lf 1103492971191943216) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247)) (lf 1053954472319729740))) (node (node (node (lf 1089541) (lf 128649974415384) (lf 1089541) (lf 1089541)) (node (lf 129205167022243) (lf 1117018059967332404) (lf 129205167022243) (lf 129205167022243)) (node (lf 1585320401054597152) (lf 74772696776712) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359083) (lf 127557308121150) (lf 3359083) (lf 3359083))) (node (node (lf 7527046286980775231620) (lf 8412490002516081475612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 8412670170690432434248) (lf 1499191) (lf 1499191)) (node (lf 15906726093) (lf 6493929535256949604372) (lf 15906726093) (lf 15906726093)) (lf 85770967089180)) (node (node (lf 10256524826167014998022) (lf 1116992771199516712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15369674947) (lf 134702523547656) (lf 15369674947) (lf 15369674947)) (node (lf 3416479) (lf 936831191771381782) (lf 3416479) (lf 3416479)) (lf 125351036878859)) (node (node (lf 1335331) (lf 9150503889449974857772) (lf 1335331) (lf 1335331)) (node (lf 15906480269) (lf 6051162634893771505672) (lf 15906480269) (lf 15906480269)) (node (lf 3309873) (lf 1044931881579446308) (lf 3309873) (lf 3309873)) (lf 125353654517850))) (node (node (node (lf 1351813) (lf 1035930175722176536) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 918834385984782390) (lf 97318390292621) (lf 97318390292621)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069)) (lf 3506547)) (node (node (lf 3288473609) (lf 9150422815860589019164) (lf 3288473609) (lf 3288473609)) (node (lf 16644513974) (lf 954875277631717452) (lf 16644513974) (lf 16644513974)) (node (lf 958547) (lf 6272631656766815633428) (lf 958547) (lf 958547)) (lf 3489988619)) (node (node (lf 10330573015638421438472) (lf 116554273030184) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1026937276964864132) (lf 134700107235348) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 3244303) (lf 7305658335394219212826) (lf 3244303) (lf 3244303)) (lf 100064618610742)) (node (node (lf 55528894275619) (lf 9150620983040286703660) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027391120) (lf 666607517547266056) (lf 14027391120) (lf 14027391120)) (node (lf 3309887) (lf 1044931881713664038) (lf 3309887) (lf 3309887)) (lf 136348770959456))) (node (node (node (lf 79791760605869320014209030) (lf 1026937269984591896) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 8486529194683838267446) (lf 3288719399) (lf 3288719399)) (node (lf 15638257891) (lf 693631314334793740) (lf 15638257891) (lf 15638257891)) (lf 3539325)) (node (node (lf 1204243) (lf 9150620974244193681436) (lf 1204243) (lf 1204243)) (node (lf 1548445) (lf 1117009263874228308) (lf 1548445) (lf 1548445)) (node (lf 991349) (lf 101165002375188) (lf 991349) (lf 991349)) (lf 126453166161960)) (node (node (lf 18143888187405) (lf 819749693805723692) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012103) (lf 1103496268921569316) (lf 15638012103) (lf 15638012103)) (node (lf 3244315) (lf 7305649331493499338784) (lf 3244315) (lf 3244315)) (lf 1053944576715079738)) (node (node (lf 56628540153895) (lf 918844280247222324) (lf 56628540153895) (lf 56628540153895)) (node (lf 1098999269653364884) (lf 6493974564656153624584) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211601) (lf 7674638261661448142890) (lf 3211601) (lf 3211601)) (lf 1116978477548142616)))) (node (node (node (node (lf 1335429) (lf 1026915279751708696) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1117009263874179124) (lf 1400875) (lf 1400875)) (node (lf 190221619118106) (lf 747672310840082440) (lf 190221619118106) (lf 190221619118106)) (node (lf 3514795) (lf 936857586492899398) (lf 3514795) (lf 3514795))) (node (node (lf 80999653353768227677749252) (lf 837755296490520604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187603) (lf 1035930175722487866) (lf 3557187603) (lf 3557187603)) (node (lf 136355080077512) (lf 936849886958714892) (lf 136355080077512) (lf 136355080077512)) (lf 9328869400)) (node (node (lf 83417800140907063963435012) (lf 126450682724392) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630403) (lf 1117018059967332448) (lf 1630403) (lf 1630403)) (node (lf 2007261) (lf 828753600967917590) (lf 2007261) (lf 2007261)) (lf 112159246352436)) (node (node (lf 2214846487) (lf 7527172396562072010796) (lf 2214846487) (lf 2214846487)) (node (lf 182524299550794) (lf 16443572408) (lf 182524299550794) (lf 182524299550794)) (node (lf 3522857) (lf 1044926384021225508) (lf 3522857) (lf 3522857)) (lf 116557293027412))) (node (node (node (lf 1409392645) (lf 918834384642424856) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 7379535399074901999670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6778806339) (lf 936823495189987336) (lf 6778806339) (lf 6778806339)) (node (lf 3506539) (lf 127556637098054) (lf 3506539) (lf 3506539))) (node (node (lf 1187979) (lf 85768349843484) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 109957605965896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15906480301) (lf 6051225691885624573972) (lf 15906480301) (lf 15906480301)) (lf 954848891969896476)) (node (node (lf 100065692762246) (lf 954873077803057192) (lf 100065692762246) (lf 100065692762246)) (node (lf 15369674953) (lf 1103496267042521096) (lf 15369674953) (lf 15369674953)) (node (lf 3211529) (lf 6125039693076896153626) (lf 3211529) (lf 3211529)) (lf 126453166161972)) (node (node (lf 11208532131) (lf 8486457131592242069548) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 7305541231908302716936) (lf 5302214727) (lf 5302214727)) (node (lf 3473717) (lf 101166076330020) (lf 3473717) (lf 3473717)) (lf 136348502523994))) (node (node (node (lf 319495) (lf 109957203165208) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 954863183003811894) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638241507) (lf 1044916486805815308) (lf 15638241507) (lf 15638241507)) (lf 3449251)) (node (node (lf 5436219409) (lf 8412616103305648078876) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629402) (lf 9150539935839179931724) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 811091) (lf 7674584206371291693076) (lf 811091) (lf 811091)) (lf 109960223064104)) (node (node (lf 50031738707987) (lf 1053958868151468072) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736546106405347334) (lf 765696606900404250) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 3178773) (lf 7305703371390492999706) (lf 3178773) (lf 3178773)) (lf 1116992771199516683)) (node (node (lf 55528894341157) (lf 954863182198259764) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916739) (lf 6493929528659879837704) (lf 14295916739) (lf 14295916739)) (node (lf 3211591) (lf 936849888703545382) (lf 3211591) (lf 3211591)) (lf 1053968763756265483))) (node (node (node (lf 109960357789828) (lf 6443188248) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 900822186095870010) (lf 4228243495) (lf 4228243495)) (node (lf 15638257831) (lf 7453205258689818394636) (lf 15638257831) (lf 15638257831)) (lf 136348770959367)) (node (node (lf 10134659219) (lf 837764092583575592) (lf 10134659219) (lf 10134659219)) (node (lf 11732412989545260630046) (lf 1117009263874277460) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 2040053) (lf 7674737328758622568468) (lf 2040053) (lf 2040053)) (lf 94567328546860)) (node (node (lf 88521223397525) (lf 94564040212524) (lf 88521223397525) (lf 88521223397525)) (node (lf 15638077641) (lf 1103478676869480486) (lf 15638077641) (lf 15638077641)) (node (lf 3490077) (lf 828753601639006240) (lf 3490077) (lf 3490077)) (lf 954873081225707592)) (node (node (lf 88859811120685952352403462) (lf 1026930672914726964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14094483606) (lf 720650713075810312) (lf 14094483606) (lf 14094483606)) (node (lf 3424597) (lf 936849888971980842) (lf 3424597) (lf 3424597)) (lf 102258474024984))))) (node (node (node (node (node (lf 286725) (lf 6442778648) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 112156226453556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933972287513) (lf 738665109840494600) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277145) (lf 127554758049834) (lf 3277145) (lf 3277145))) (node (node (lf 352267) (lf 126450683084824) (lf 352267) (lf 352267)) (node (lf 1433771) (lf 9150485882748046737466) (lf 1433771) (lf 1433771)) (node (lf 15503777959) (lf 738667310608580620) (lf 15503777959) (lf 15503777959)) (lf 94567328481304)) (node (node (lf 12013723795) (lf 94564442800168) (lf 12013723795) (lf 12013723795)) (node (lf 12685090993) (lf 9150639019429028773972) (lf 12685090993) (lf 12685090993)) (node (lf 7986798647) (lf 6051225692985136201750) (lf 7986798647) (lf 7986798647)) (lf 954857688331354156)) (node (node (lf 88521223348365) (lf 1116987273641361452) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1103492970520854566) (lf 1663051) (lf 1663051)) (node (lf 3195173) (lf 936849888300892192) (lf 3195173) (lf 3195173)) (lf 1053952273296474184))) (node (node (node (lf 1204363) (lf 109955995041816) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 136347495645236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738461) (lf 792708307113869320) (lf 14832738461) (lf 14832738461)) (node (lf 3457381) (lf 114361558040656) (lf 3457381) (lf 3457381))) (node (node (lf 95118293049477) (lf 85768349745180) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 7822338331533634011208) (lf 12550824099) (lf 12550824099)) (node (lf 1630361895557480490) (lf 1044949472155140108) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452897726488)) (node (node (lf 954848892909928580) (lf 918834384642424872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 1103458883646619656) (lf 14161600707) (lf 14161600707)) (node (lf 134156258083004) (lf 7305703369191469744150) (lf 134156258083004) (lf 134156258083004)) (lf 9060433972)) (node (node (lf 1318945) (lf 8486403088396713525292) (lf 1318945) (lf 1318945)) (node (lf 14832738507) (lf 114357061746768) (lf 14832738507) (lf 14832738507)) (node (lf 3375405) (lf 765702102512386084) (lf 3375405) (lf 3375405)) (lf 1035944469373550603))) (node (node (node (lf 11074084997) (lf 1116992771199516696) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 7822320307239519846454) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369789603) (lf 5903624713299868942348) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 95667176423558) (lf 7379517370382741323804) (lf 95667176423558) (lf 95667176423558)) (node (lf 100617327796375) (lf 1026930672914923592) (lf 100617327796375) (lf 100617327796375)) (node (lf 15705358510) (lf 6125039689778361270292) (lf 15705358510) (lf 15705358510)) (lf 1116978478555529244)) (node (node (lf 48930482233367) (lf 1117002666804314152) (lf 48930482233367) (lf 48930482233367)) (node (lf 15369609349) (lf 1103472078054785036) (lf 15369609349) (lf 15369609349)) (node (lf 3178765) (lf 6125057707475405668378) (lf 3178765) (lf 3178765)) (lf 136348770959412)) (node (node (lf 12013854883) (lf 1053936877918961708) (lf 12013854883) (lf 12013854883)) (node (lf 6510223437) (lf 6051198663690790535176) (lf 6510223437) (lf 6510223437)) (node (lf 3359035) (lf 936838888352776228) (lf 3359035) (lf 3359035)) (lf 126452897726560))) (node (node (node (lf 1630343) (lf 1117002666804314136) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 100062001315894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906676901) (lf 7305586270103599759372) (lf 15906676901) (lf 15906676901)) (lf 3219847)) (node (node (lf 10805715081) (lf 8486457122796149047324) (lf 10805715081) (lf 10805715081)) (node (lf 103366643761306) (lf 1035940071327137868) (lf 103366643761306) (lf 103366643761306)) (node (lf 2007251) (lf 747678906165018644) (lf 2007251) (lf 2007251)) (lf 9060433960)) (node (node (lf 102265051635850) (lf 125351037239336) (lf 102265051635850) (lf 102265051635850)) (node (lf 48933703852103) (lf 1103490771094913056) (lf 48933703852103) (lf 48933703852103)) (node (lf 3227927) (lf 127555698114586) (lf 3227927) (lf 3227927)) (lf 102260621656075)) (node (node (lf 94569074278532) (lf 1053942375476805684) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531287650886656082) (lf 6051225685288554807304) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3408201) (lf 891803991590617126) (lf 3408201) (lf 3408201)) (lf 774704900767711256)))) (node (node (node (node (lf 286739) (lf 136347495235608) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 1053954470104891444) (lf 22542605918217) (lf 22542605918217)) (node (lf 66526963769369) (lf 738665111585325064) (lf 66526963769369) (lf 66526963769369)) (node (lf 3473755) (lf 891809489148756016) (lf 3473755) (lf 3473755))) (node (node (lf 1400971) (lf 1053967664244621336) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 954865381624414266) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904835915977) (lf 828755799320117260) (lf 136904835915977) (lf 136904835915977)) (lf 100064886702104)) (node (node (lf 7748434236364146507923) (lf 100059182432296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12617973936) (lf 136347495694426) (lf 12617973936) (lf 12617973936)) (node (lf 1693419988264583256) (lf 828750302432985110) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1035922479140667403)) (node (node (lf 6936696433977169445004) (lf 819749696624312364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129206375243971) (lf 1103478677137915946) (lf 129206375243971) (lf 129206375243971)) (node (lf 3227943) (lf 127554086961184) (lf 3227943) (lf 3227943)) (lf 1026932874555457612))) (node (node (node (lf 1597587) (lf 6442876952) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 136347495694388) (lf 129204227498147) (lf 129204227498147)) (node (lf 193520556769312) (lf 101164197281800) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408231) (lf 108857557303358) (lf 3408231) (lf 3408231))) (node (node (lf 7526974222789667537028) (lf 774704901304713244) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387172460461703188) (lf 9150503904843137646664) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15772246187) (lf 6051207677487115059220) (lf 15772246187) (lf 15772246187)) (lf 136347495104523)) (node (node (lf 116558702747780) (lf 1026920777309929512) (lf 116558702747780) (lf 116558702747780)) (node (lf 14295834819) (lf 1103473177297993736) (lf 14295834819) (lf 14295834819)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675)) (lf 6442876939)) (node (node (lf 10625756950164884619280) (lf 918828888023990316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027432077) (lf 5460866824533992112136) (lf 14027432077) (lf 14027432077)) (node (lf 3522861) (lf 7305703376888051138596) (lf 3522861) (lf 3522861)) (lf 1117009265149542484))) (node (node (node (lf 1155205) (lf 102260621656088) (lf 1155205) (lf 1155205)) (node (lf 1351104630041640972) (lf 9150485880549023481910) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15772442819) (lf 6493920523659648335884) (lf 15772442819) (lf 15772442819)) (lf 3391859)) (node (node (lf 3288473613) (lf 9150404801462079504412) (lf 3288473613) (lf 3288473613)) (node (lf 101167352037526) (lf 8634103157169387765832) (lf 101167352037526) (lf 101167352037526)) (node (lf 24696717360) (lf 7453205263087864905748) (lf 24696717360) (lf 24696717360)) (lf 94560953106443)) (node (node (lf 48929945329673) (lf 1035940071326973992) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026932878649868420) (lf 1103473178103300116) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 3293453) (lf 738675005445144602) (lf 3293453) (lf 3293453)) (lf 954863185889493046)) (node (node (lf 8338730055520019054755) (lf 1053936877919010860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912656949392) (lf 828743704423596040) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162431) (lf 828759099599880230) (lf 3162431) (lf 3162431)) (lf 128652189450336))) (node (node (node (lf 79791760533807327459983364) (lf 1053954470104891416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488437388) (lf 1035927976699232310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1612353544697692198) (lf 693631312589963276) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3441021)) (node (node (lf 14027071633) (lf 1116978477548650524) (lf 14027071633) (lf 14027071633)) (node (lf 12685107373) (lf 9150639015030982262860) (lf 12685107373) (lf 12685107373)) (node (lf 1728691) (lf 6494019607249497178132) (lf 1728691) (lf 1728691)) (lf 125353386082344)) (node (node (lf 18143888236565) (lf 1117018059967332392) (lf 18143888236565) (lf 18143888236565)) (node (lf 1477229061658452038) (lf 1103478676735262756) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 3490073) (lf 127553684307994) (lf 3490073) (lf 3490073)) (lf 1035930175722176523)) (node (node (lf 1026915284114751620) (lf 102261024309300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832804051) (lf 7305604282303086018568) (lf 14832804051) (lf 14832804051)) (node (lf 3457357) (lf 1044949473899970598) (lf 3457357) (lf 3457357)) (lf 85768349646872)))) (node (node (node (node (lf 1106053) (lf 954857684640038936) (lf 1106053) (lf 1106053)) (node (lf 1333088032240467976) (lf 1026937269984591924) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 50033349713947) (lf 7305658325498614562824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408225) (lf 127555160703024) (lf 3408225) (lf 3408225))) (node (node (lf 42334217707533) (lf 774704900767809564) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 1026922976333479994) (lf 1466419) (lf 1466419)) (node (lf 128108541542600) (lf 7305703363693911605260) (lf 128108541542600) (lf 128108541542600)) (lf 116557292929048)) (node (node (lf 46731190542357) (lf 6040223784) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366442483872) (lf 1117021358502264922) (lf 103366442483872) (lf 103366442483872)) (node (lf 136905574121656) (lf 6493992586751244533782) (lf 136905574121656) (lf 136905574121656)) (lf 100064886702132)) (node (node (lf 8117414155484147122316) (lf 7379535393577343860780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128656485138570) (lf 1103496269726875696) (lf 128656485138570) (lf 128656485138570)) (node (lf 3408169) (lf 747687702258040868) (lf 3408169) (lf 3408169)) (lf 1117004867103031372))) (node (node (node (lf 872488965) (lf 136347495333912) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 1053968763756265524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1859683) (lf 891787498916200456) (lf 1859683) (lf 1859683)) (node (lf 3391851) (lf 15569977406) (lf 3391851) (lf 3391851))) (node (node (lf 647185) (lf 9150359765465805717532) (lf 647185) (lf 647185)) (node (lf 34638307680295) (lf 8486457146985404858440) (lf 34638307680295) (lf 34638307680295)) (node (lf 15906726061) (lf 828744804740546580) (lf 15906726061) (lf 15906726061)) (lf 85771235524636)) (node (node (lf 10256632915856673923078) (lf 900822184887795752) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14295867593) (lf 134699301715976) (lf 14295867593) (lf 14295867593)) (node (lf 3482023) (lf 1044949472826228758) (lf 3482023) (lf 3482023)) (lf 125353654517812)) (node (node (lf 2617548835) (lf 954857685043019820) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898132620) (lf 6124949611188743929864) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3375413) (lf 891813892295540772) (lf 3375413) (lf 3375413)) (lf 126450683035659))) (node (node (node (lf 1105927) (lf 1116994970222805016) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 8412634131997808754742) (lf 130304007577771) (lf 130304007577771)) (node (lf 195720855199842) (lf 7453151215494289850380) (lf 195720855199842) (lf 195720855199842)) (lf 3252619)) (node (node (lf 5435957257) (lf 7822320292945868685340) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 8412670172889455689804) (lf 1531963) (lf 1531963)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947)) (lf 9328558120)) (node (node (lf 1269787) (lf 116554675683368) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 134705744871444) (lf 1630279) (lf 1630279)) (node (lf 3260687) (lf 747682206444732442) (lf 3260687) (lf 3260687)) (lf 100064887046198)) (node (node (lf 29140078370853) (lf 9150638997438796218412) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728595) (lf 5903633718300100444168) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 101166210334758) (lf 3350935) (lf 3350935)) (lf 1035953265466703883))) (node (node (node (lf 79174032212100) (lf 1035944469373550616) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 9150611981338590085174) (lf 4228259887) (lf 4228259887)) (node (lf 128108608643271) (lf 6051252709085342334988) (lf 128108608643271) (lf 128108608643271)) (lf 3383707)) (node (node (lf 1543675923) (lf 9150638988642703196188) (lf 1543675923) (lf 1543675923)) (node (lf 12684992669) (lf 1026937269984690260) (lf 12684992669) (lf 12684992669)) (node (lf 958565) (lf 936849887495585812) (lf 958565) (lf 958565)) (lf 136348502523944)) (node (node (lf 1279039888305635348) (lf 900814488306352172) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13490512009) (lf 134701180977188) (lf 13490512009) (lf 13490512009)) (node (lf 3277083) (lf 7674584212968361459744) (lf 3277083) (lf 3277083)) (lf 1116994971229945914)) (node (node (lf 88858040197222780681601030) (lf 954873077803057204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728711) (lf 828750301493461000) (lf 1728711) (lf 1728711)) (node (lf 3244369) (lf 792726998811541546) (lf 3244369) (lf 3244369)) (lf 94560953106456)))) (node (node (node (node (lf 1597573) (lf 1035922479140667416) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 6443188276) (lf 32438747504683) (lf 32438747504683)) (node (lf 1558295504352788506) (lf 1044926382142177288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3539297) (lf 108863999901766) (lf 3539297) (lf 3539297))) (node (node (lf 81000833945388945089052676) (lf 900805692213231644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 1116994970223116346) (lf 3959873587) (lf 3959873587)) (node (lf 1925227) (lf 101164465717260) (lf 1925227) (lf 1925227)) (lf 9060483096)) (node (node (lf 83418980732527781374738436) (lf 128649974415400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1663171) (lf 1117019159478976608) (lf 1663171) (lf 1663171)) (node (lf 2007229) (lf 7305658333195195957270) (lf 2007229) (lf 2007229)) (lf 112155286732811)) (node (node (lf 4228128799) (lf 7822320301741961707564) (lf 4228128799) (lf 4228128799)) (node (lf 1495239061920104460) (lf 16442392638) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3195179) (lf 828755800930730020) (lf 3195179) (lf 3195179)) (lf 116557561462868))) (node (node (node (lf 2483134469) (lf 954863182198259736) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 837769592289312822) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7181492323) (lf 1044949471886704648) (lf 7181492323) (lf 7181492323)) (node (lf 3285391) (lf 1044949476315889738) (lf 3285391) (lf 3285391))) (node (node (lf 1187975) (lf 1026906483658752028) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 1026930672914874440) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1067481769849749676) (lf 6125012668180596998164) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 954848892238331932)) (node (node (lf 18143619768341) (lf 109957203165224) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295834757) (lf 134699301928968) (lf 14295834757) (lf 14295834757)) (node (lf 3227913) (lf 828750302701420570) (lf 3227913) (lf 3227913)) (lf 128649974415371)) (node (node (lf 11476967587) (lf 8634031084182186917932) (lf 11476967587) (lf 11476967587)) (node (lf 1712209) (lf 630578720528236552) (lf 1712209) (lf 1712209)) (node (lf 3506485) (lf 127555698196516) (lf 3506485) (lf 3506485)) (lf 136347495645195))) (node (node (node (lf 581639) (lf 109957605818392) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 8412670160794827784246) (lf 130304007577741) (lf 130304007577741)) (node (lf 128108474425509) (lf 5682272791614206427148) (lf 128108474425509) (lf 128108474425509)) (lf 3473785)) (node (node (lf 9731940489) (lf 9150485866255372320796) (lf 9731940489) (lf 9731940489)) (node (lf 1414162721943142426) (lf 1026932871938129996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 811059) (lf 738671708655091732) (lf 811059) (lf 811059)) (lf 112159246352424)) (node (node (lf 85231410240267290920763402) (lf 1117009263874179112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15503794375) (lf 1103490770692259866) (lf 15503794375) (lf 15503794375)) (node (lf 3195157) (lf 891813891624452122) (lf 3195157) (lf 3195157)) (lf 1116992772475125814)) (node (node (lf 88253503491431971867082756) (lf 100061598367796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (node (lf 3227975) (lf 101166210547750) (lf 3227975) (lf 3227975)) (lf 1117019160754192486))) (node (node (node (lf 109960827576454) (lf 125351037190168) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702699) (lf 900822186498523194) (lf 11879702699) (lf 11879702699)) (node (lf 128108608413863) (lf 720652912099065868) (lf 128108608413863) (lf 128108608413863)) (lf 85770966892568)) (node (node (lf 10403094675) (lf 900814488306286632) (lf 10403094675) (lf 10403094675)) (node (lf 1432179320012849198) (lf 8486529211176512684116) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 2007269) (lf 891794095985967124) (lf 2007269) (lf 2007269)) (lf 819749699509993516)) (node (node (lf 88521223397517) (lf 94564442865708) (lf 88521223397517) (lf 88521223397517)) (node (lf 14027399305) (lf 101166210785318) (lf 14027399305) (lf 14027399305)) (node (lf 3522845) (lf 7305658338692754096160) (lf 3522845) (lf 3522845)) (lf 109960223260744)) (node (node (lf 127005875298467) (lf 1035937872303685684) (lf 127005875298467) (lf 127005875298467)) (node (lf 53332287332425) (lf 6125057697579801018376) (lf 53332287332425) (lf 53332287332425)) (node (lf 3473749) (lf 101166478983210) (lf 3473749) (lf 3473749)) (lf 109955994943512))))))
set_option maxRecDepth 524288 in
private def p25561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe52105c0650415081e0328206840b0194102420980ca082211fc08f047d08de04782368473023c11c4e53811e394a11ec08f0479144e27e851287eb14041fa4e55811e39521b1c06706c501fe030807e815f022c05740ad811602b2059c08b016501ee030807a8a2f13f428b4e49811a39220b2c08d02c905a604681689e8f12e42934ebb80c63aea7a2cf1100d93b460318ed0889f113c0194f43875e0f42776c5bd0b5b19242d64ccf81aa3bb20c8c2f304cd04f6031813c831f0644292818e98fb12f413345b38b6605c40b78c568b6731f40b98cce844f021c0d182d9044e057a2cfc5b30b3d3aee0218eba9e83010c06f8e708aef15ac182c5d50609089e2bb82268b470bbc17345778b4615da2eac6130ba9163e13e805d0b1d3b16292830e8b1f068c16c8ec5060a163c32b85d09d1b011c7464f3f8106033c124803f01393cf60468f349e77076c72848b182e622c279cc28105293cde0de81ec9dfb0d7c1fe45579dfa089a11dc08f0475105e20b8e568177155c05d4f3581e2031a299c53301413cce043852c9e63176c29d453180b202242988f229e5f09e476245df811e09fc063439381220e4a2aac0ed0365154605d85510aaa199432b853b0bbe01bc00483589e5b019414080c69df33be40d74f2b8346021479545938572164a795c0fb057214b2794c03701413c9e29f85a09e470ee402c831b1e453c9602c8f2386d20d6a790c0bb0aaa14fc038455b8ab602ea09ac059028a04d2783c1451e0d3c7e2a880ba8c9f19b432784e29e3b0164107803b00d93bae16c82fc9d9f0514069821104ea164e02c8eeb0c26164c0fb800f000e3b3a775c0590a8615ac7754f1b80b2051409b45d38c7e174a2bac5670ae93b5e00a80bb1dae14aa2d2c6130b493c5e0d180851e2d17960df826a8baf175c2f24f19830e3a2278bc2fd02be3c562ea86130af114ce29980ba84b3013412c8f13837e079a2a9c55301753c4677c81aa9e1f0164065809d00de3c3629f854a844b0b641124ebf80ca3afa785c08704493c2607f81989e0f0164069819d035604cc2b385828b4718fc2d1454f8b4a184c2a74ee18116038c12d8ee09e0b1434335c5190cb219b43354f038b7a166e324859a8a1f13d41ec84090a1d3afe1408ebe8c1719b4305465b8cba196a2acc559017517ee33685fa9e0313ec14d82ae9dff0a6c1564ec181c23b0277ec0bb1dae167a77dc6570b1d3be62c1853f8cae14fa776c05d04223bb277bc05b02693bd60a281aa8a5b016c29645c78cee171a758c4fb055a3ac42864079808a01e2776c03900d9152633385489caf138c28c8e570c993b262718ec90c413b8602680ac8b17199c2cf454780ba3bb2299c5510cca151a298c5e5017614cc2ad45298b16164c29485310a76178c7704ef38aaa02ea770cee100e13bc632b85de9ddf164c30985e29ddb06ec0fc4eeb80da00140994ee9813a0a3c2a485b38cce16ca03bc04500ed3b9e04880c69dcb3b9405d4ee39dc602ea2b3c6570acd3b962b386570aa93b8e2ab8569026514b605d85550a5a159c09c45b58a6216d2770c00906b53b0604581871d81158e33285629dab016c76a4edf80da3b0e05d8ec30a753b7631f85769d973b2c2c54edb834204ca76cc6650b1515ce33385728bb719942ed4ed78cce154a0b3c08d02cd3b5607d8ed381761554296856702693b4607e813c9d9f04cc0368ecd8ac63b2e332853a8abf199c2af4ec98cee19321cbc091072d3b1e29885928c6f19b431b41f181c60a520f4c1e9003a07c20b5c08d02d53b160dd81f682d704140b54ec38cca1542760c04b01593afe0de820280fb018403e4647899614de29b86469d7b007c01881e69cd3012473446698cd2146275dc0e700ed3ae6046816a9d6f0d5c1fe4ea79d4e171a28ac5010a29071e0e381c909e13a6617a84271d3114e627e848f0a25143e1f486010a1e14e43304eb5835210ba759c15902ed3ac632c85b98cda16e2754c51908623aa43354eaf89fa0b4c28a4ead9cee00ca2e1c6770b853aae21685fb1d5319b430b4ea78cee16da73cc2af0b77146473c85ba8a6b14d433585188af715ec2fec65d0bf93a9607783168adf14e42b745f98bf2182633b86088ca3106c271860d0cba1942751c2e505ce0a9c11c4ea18af63a7e32e85ba9d3b00b401784529d37073414382389d3306c405281949d2f0bd42934e95850a08e2749c42d1d23196c32e86189d1f006c017834c9d1b018407480769d17024419283969d1303f40924e87824a00b40f64e8585de0ba22e7c6650b9d3a0e179852698730d9c61c407980c2039c03c40018012001400083bb06ce0d6409a85e10ad318fc2b44e8186c639fe23b84f09cfb13dc22d8e7b8a32189473cc65d0cdd39de0e081c309e139d607381b29ce7039c738c06100ed39be27e85149cdb01841c0807a872302441c84e6781220c7c7334e6b80ce0dcc18e83629cd30184075837f00f1399e1d283909ccb1414207850e89cf12f42738e63884e0bdc2934e6189ce0bd472fc4270a4d39761c68e5b8832396628c86091caf19dc3344e55895208ee143823a9ca7071411b4e5189ea143422c8e4f8cb2188e33686229c9b14642d686490ce1392e1c6841e9c9304340b24e4789ea141428743dd87ba0f7c0194e4583ea0852285c4f50a15390e1e283c915d1) (q (ReplayFast.packedGroup 6 0x407e3bd8749203b141480d4c7f82e631fa80dc4f51e09327e6b28173193d406614281c50409404e1409012a02f013c05842db844619a42e382daa02b072c0e684f0a02706f4102501181e20f4a7c3c31d1f0d403e07680c6a01b09fc14a500b84fe094c0df8236a0130f6420d50079c9e1432802c43b08b13dd602a8f74a00719ac723500189963ffe29b865e9f3f3e7c1ac4ffd98b605246214ffb8282053c6944fa381de038462c435d87760da47d1835c9ff300dc7fbc39b013d3c2e1228f0a9feb01440954f0b813a153c7854ff3834203ec0af4ff19e1a02727f7c61b0cdd3fb60858eb89da7016c7694f279e4e3c2a7f5c05508ca07b27f4c05500653f9e0dc82471e153f9622584f08b3f09cc147859f1e153b960ce8ee5026d3f8e12f80e301610986133826b031a09827f0c2a105c53f7e21c84589fbb184c310412f81fe05a2094c12f003604a27edc4f70cdd3f6624885129faf13e432a41798afe05e27eac61d0c713f4e1588fd189be11621aac4fb0ca90d2e1a5801f06a93f3e32a8fcd8a6e13427e5c0e501613f2614c85c105593f1e300866e9f8b17ec311845709ba0f9a7e1c6690c5a1292253c6550c6a129a7e0c3db07e93ee630b842c8fbb1804330850a8faf02140448fb107b21f2630687b78bfa0fa23d3c65b07d21e4626c850a8edf111c22280328e7713d429a470f85de149a269c4d30f9117ce31a865489e715fc28c44d589f619a414d85c705bd134e3db85f309a6021404484d50a4e13cc28086690f4e18247d844d5810a022426a841f0c2219bc27d873a89ab021404384d509c219a42e382df05da1dba2f9c7b7010a022420e860f0c2217bc33785f309f21e4421187a68de70a6c16f44d39f72134c2f98791096a12e43ee8fbf0fad17ce04480831f6d134e04480870bde17cc3eb84b30fba129c26986548be717cc2d78083010e3efc3ee84b70de61c3a7dfc089010e3eca7dcc089010618f431a85f11f7212e43eb8fbd89ee1952379c24f03b21bca7ddc66b0a153ee63c88fb7878e0e7a7dac28b034e0c4a7d9c43b094d3ec61ec841e9f5f022c07080c69f5b006c0f34e99884e3a6417a80c701160652326c46f0c6619327d5c04f015d3ea602881ec9f4f15242ee4fa586b63e8e79880709f4303bc063455989fe07b2182c277060a15627cfcf3100dd3e760748e6d809239b27cdc1a5057204ca7ccc0ff02fa05a27b9c4b31ee53e5e01d8070889f11442274481890213c27cac45309e13e4e212852686533d040c7432786520c9c2784f918bae0d622abc08704f60b642ab4f8f9e520d32185c18d0616149a7c6c12b084a06527b0c25f1ec13e2e0db8f1d1f133b2c0fb4eef9dde07ea7c3c37506c53e1618385269f073c3404f4f81896a12c27bfc0e91db53df6141829486030b641804f7b8846149a7bcc2d90346057a7bbc42b07953dd679483509ee7110c2584eef9dde0d727b8c42307e906b621581ac9edf39dc0f640159dee15a400a426381c20f52130c26304c2149a7b6c5c70cd13dae018834e8ab717642ad853b0bae01c47b4c00906b13d9e0b681249e3f3c7c2ae4f658046079a792cf2500e93d8e73b81ee8cef0c741b145a18cee16827b0c3b1016109a60d080fb1ded0996134852304c93d7e18e837506a13d7625a85269eb739ec22c4f5988ca0d427abc03903363c46788806e9eab0dd43364f53820613c27a8c31d06a13d3e25b826a9e5703bc0d94f2986460c8619084f09e4b14ec78fc5631ded3c3e2e185b69dd3039c76dc0451ce13b3e3378e878c3610b2338c0cf007e09243384e818be219ba61cc3d907cd16c676c85b1051d19de77d8f2e8ceb051476d467381f604e2338c0831dd114ce04185328cdb019c7404531877a14c2294c05f0a51089e13d8226844b021c112466784fa3caa332c0831e1d19760288e86826b067409a4657833a3b3a324c3bb1e4918fe0418f288c770db461c407180b201c2036c05900d901ce02c807280df0164037407580b201d20afc08502bd07de02e81f68143020c0504161810a05821adc05f06b50276041809c86b3017c1ac435d80be0d720fdc05d03f507f602e81fc83f301740fc413980b604e209bc05b026d04ce02d8132813f020c04f4631878e0e72158c4fb05610abe27d82ae856713ec15943ed89f20fb21f5c4f907d50fa627c83e8855b13ec156450d89ea1432288c4f50a210f9e27c83e688b713dc22d445789ee115a22cc4f708b101de03180768c4b197431845c58cba17122ccc65d0b31187632e86248b5319b42d445618cae15822ecc6651e3d17362ec85cc8b8317642e045af8bb216ba2cec5d90b3915fe2ec857e8ae317642b8461b8c3a186a308c61d0c21180630e86008be318742f845e98c3a17a22bec61d0af918d6324863a8c67192431945ef8c9217ba313c6490c4d14be33b852e8c5b19dc31a46138cee18b22c4c6130b11181e31f86068b0b18fc2c2452b8cce14aa2c3c6670b0d146633a85188cdf19cc28c46558ce21462329c66f0a31138e32a84e28c9b194c271452f8c9a138a00ac52f002914ae29580149e8b034c02c8f449e9b0b640d1827b05f93cbe02e8f2e9db703ec02d8eda9e9701440924eff89f63bfa74dc08f1d353a560478e949e9303bc1ea40b5811602d2058c08b016111a627f84688407019410143958122) (ReplayFast.packedGroup 6 0xbe43cb87c10e2619f4048808b010200640478029011a3dcc3ed874703de07746a68c831b72367c0ad815d0132025c10f822107110be605e80910116108c36b87e3096a0be236bc713208a088c21187c10a0219545ae85ad02b21b2c17a8527061e12e414587470fb6077412546c5812a1a3c38984e3053e054c3d784f90dae1bf432a86350dfe1f8c11184a308761f6c3ea80bd0d8a0ce41ea46c5811e1b1419c83c90f111bfe048808f096a12c421b84491cae141c3ef46fd87b21f0236bc0bd07a6054c04a868f0e261f543cb80910056006404783c70d8a1f8c7b983528d8b088c6fe46b983b2116a359c1f50c991a661e284c88d1f054c737468187924102271c09502a639bc3af446d9fde10ba04ac095203a1d5a17dc223071a37ea16ec60107cd0af6045802700320234095819684c318042714095812a0af416e84f505f6098434042fb89ea022c04682f5084a065c08885190a6a170432c8e651e021a2a17cc7bb076d0b7615e902b05b90af635c82f5057902560a980950ea605640b680bd011a301c34740958dfa1acc27a81532092025429a865905f211b472387cf02b20bea236d04902a61acc37e82f909ea025433486130a0a1a640ac83db07fa0d5c26087b9087211b234cd04902a61acc37e82f9012a0bee359829f16ba115482480c301160064014808d0982082c0f586c485f313d404a82f9205a102c34c42f98cd218b411182db8876128a04ac50509ea02440458081011e023433785350c361964732850b0816025434c8f730f461e0c3da833702b21e3c04d8c6c812b0a7c11182db1ab634946478dfb05f60be404a81711daa0ee4218469982da022c04687a90f0e1a6419b86d718d91bf60a984010116023464f86908d671bfc38386ff02a6412438486fd084a1acc0ac8c5e8dfb1c24048808b011a1a1c37e86b302b231b46b08d091aca10440a4870117da0cdc1bf87050736358a62fc6b30d0e02f4046870d180f06cc0d48d3e8dfb13d4045808d05ea065c38681111cca1bf432c85b91e011c1e37e8687053e1c1c2048119055e16fc30083e907b21c223ddc33707a91e9e15785c10cc6142a3cdc08b011e09ac13284bb206d1e5631385bc8edb0a6408a82ae8e9f0a6415747498b82198c38dc5050a191c5e14c8eb0857b13d438b82bd0d1d1b5e04d8794871733140b88c4887130e241c58ed68d8b1b141238d071a9d1b1662f8c6b057231ba0bcc1790a311b062dd8efe82a7054c16a46998f761b12348c4f5080219bc32986010f4d0b7627a86990e9e1e7c130c66b1cc9054e82480c3017a02440458019011e00a427e8e710406054c17a8f8d061a0b74348871b0dae09840f386fd0d82076439b8f730e82088c3a48527084e1c84395838d192209246f947498e6202f404784b90e420f4c1e3828d1be91b0604786c084c30c3417a808f0e920982348c2f51f1a0c34045808d0d2210940cb876582221ba23a4c0190052413425d81ec8dd30a6435fc6bf055d1b066a486c105b2365c60382111b591b066d08d150572364234ec4fb0ca51a4604580270032023c014808d0256065c290826b03ce1a44374879b0d3a1c2408c81d7195e334c15c8cda8d230a6436086910eca1db4372c119055e413c35d46c185321afc78082ad0d82046434281d70d0d1b0637281d70e0d1afe27d85ba8d77100c2b7c3d907d10b763a4868f0e2e13ec15ec29b1cf2022c04681110232065c212874e82a700a401382ab2092054c01584fd07b60ff47aa851282a7009c00c8125017a39c4824808f011a0af40a987490d1e1c5c3a7829b055e16fc3008cb905ba41541ec875285bb02f40d942bd857a0b74345811b0d310b7608b81150e490af634086b702321afa0a9c153004e006409280c30052080c82480bd0d7e06cc34c80bd003239c4045808d195615bc0a3814517a9054e0138019024a030c0148203017a39c4824808f011a0b7435d86810d6e0a7c15785b70b7e170c30081530ade0af45e0814707d20f6436042bd853e05140a88cb3057a13641f4456f998e32b415c8cca82a70a7c35b82af0b7e15bc34080270032049405e8e71011e02340d3815319f632e216ec0270032049416e903299f733ec0a482b919d9054e0a98bd105722f2282ac3e9028e05245e250338d2202f43b681b320a90b760138019024a030c0148203017a39c4824808b011a0b740d98cab2066056482a87b0a06702345e18149206532ae6558c4302e232b265cccb3197133ee5e8814919f532ce65982d919550b7614f808d0d161a7415781590b6e32ac65f85c705720b7282ac40303523342829c3e920a30abc827c5c10c053e360458027003202347c6818e9a93022c047808d18d235241228d4aa09b0bd4045808f011a0994136830d0a420652825c0190052079a683cd470572341a824c0270279411e23a84f0a08b13ec3a35043877e410632a8f6d8a6e13225aec08f011a0b7c5ae8f6ca07f156413646478c8e195281ec6552077189c22b5039888213c281bc019005207b281ac5f309451eee0ac87baa067022c0468cc31a8a05d463a5031853639e2817c03700de3c3431f47cf8f3610043d847a98f5210043e7502d811e02346b28dff05b23862815c4f90802400a814c28b0999409e06180bd0529409629b86548f6f1edc32950239f8e0f9a810c4f51f75))) (q (ReplayFast.packedGroup 6 0x2f965f28365017e0f546474cdd888211a2665c4eb07f930a66148c1e991f0f242738061199630f25f2c3c9191e0dac5d98be4999b10e422b4c8384fa164a5f2cc8f06d6320c5f283c906ca139c05f806500460f546f68ccd1b8e083c37b4ccd88ca3ea2647c3c906ca139c6478ccb88160ffc68787aa991f02fc0338cca99070f246418c8e99970f5471c4c8f86ca02fc03383d51c75320e1b583c906ca02fc1ea8e4097cb0f241b280bf17ca0f546814be587920d9405f806717ca0f5467e4c7188463f025f2c3c906ca0dac6378be509ce12725f2c06519d6139c2328cdd041e1bdc5d9ce930a212ec601280170a0213fc1a847a186ca31ba3c5c025002e3d623c2c465191d1df63be8d4102e631ea3bec17502de31c23acc06700c634440a08ccc8e9b0ae413e8ee48e97068476a47158cb21bc62dc82ac8dbb1b745e28baf0ddf05c45e146dd8dba2ecc0b98be48dbb05d40b78bb08d9b0f243aa40078026001c7d246a78a76176c1ac46a39f4e027a28bc2d30a2d1a4e0f686898976149a273c5130dba3abc36686a30d12139c032806300c2008400b86ef0d261d2c3538c831a4205046928cfa8ddf3abc3448491091e1a9c665874c8d4f1b74366868900ca005c0118e6f03da1bbc3538d9b061a084c6e946ef841e084469f830d1b651b76351868909ce0efc03380610dd61a0c36e83850922123c37786f10da60f1c21c86df08ae0cdc31486e30c0204641f646cd8d461a2428980610042005c36686830da6343c09586e302322f52366ceaf00ca018460e806317c6005c011878503da303c61a82b90e2a076c3ac46a380c21a2427384fd017e0194012801700460d9473785131d5e1b3460e86a3190607b41a8834f181e108c1068c27060e149c25e8f7c8d47009400b86eb0d463522366ceaf00ce019403183691a62379c3668e2f00d60ae436c46cd87921a7a351c49107921b72344c6890d9a1a0a344c4e70efa1a246d686a28d131a2439684031a1e1c8a351c3bf00ce01841c284910f860f1c3c583370f42100c3514dad83b639f2641c48b0f0a0f246414d9980ce01940308c171b32084c6e84da180ce0194030836706da305a6cfc2991b2f076c6ad4d919cf63f7a3c2c48b09221e126b0c20d041e309a6adcfdf1a9f1e541564d4d9d0e192a6a4cd0f06a11df66a48d0f0ef9352634f86931a1e0ffc34b4d3f80c6018468d8c0f028a35e25eec211029e335a366cd0f0d991cce5ee814317991a9e032806300c2307469081451b01139e737806500c60184010801705a6144c27386a7183a37b469087330e9a05046768d259a1e04aa399c0bf0e651d36344868300ca005c01181ed0d46076c6cd46a780ce018c010801707fa343c1eb812b0e9a1a7c34b83ff0d26123c24886a68e9b019403180610e9a2f6c0a78cb08e9b0194030814902862f22353c6830d1a1a2435186a709f60a640ed84391fbe141c76444e78a2639bc16984e70e9a343e03380630f4b0f6c1fe474d8e9a123c3be869f0d2e0ffc349477d8efa101c201877e8efb1e74206877c8e9b332c3668c8308061e940fa874c99071d540fa87c68d9b1bac20186e289cf018427386cd18791cce24883d48d9b018c03080c5017e019c010801707fa144c1ed812b17aa19fc36684c707a612d473046cd817e1cca273ce6f05a6019c0318021002e139c69a83fd0a260f6c0958d010282332c247848b1905139e73784e705a602fc03380630042005c1fe851307b604ac65d86cd19961cce24783d48d9b018c0a58d13061a3fec10886d302321b8a273c0bf07aa144c16980bf00ce018c01080170046123c2488ccb03da0f4c0a0814507fa0cdc0958cd119be06cc399820f09ce1b32665c68319961a32684c13f17bd33266648145029632da664ccc90282343a683c0bf05ea06ca614c20d1851332e0fa86a69973149c212842706991d7e17683128cff1d7c33f4cb3a09e3c02655c06500c60a841684c9f8422083c6d547858e9607d43c24c838d261a7c3518c830d2d3246033806508821222647c017004607b2641c6d71f7131be05f83d498db019403182ce98bf147c81f4c078a8217841b48359001201ba294c52903f12fb61508b5d85de0b923e7c043072916961d48579863e0e422a6c1c70405057e16c82450a9a057c002800f0f9d15362bc8edd0b4a15341128007013923961788e5e8f9f09cc7854673834219ca3dcc01d02491ed613c81fc8273069409c439581be01ea196c4f109560cb41ca47a98caa18d425047a38c6a183a3c7c2ed1fc11e263c4878f0fe20464472478f822a046c43a4789906222fc08b8a168cff19fc34b811b0d111d7e3af86b502321af23afc117022a1c8a399c75f0dde075c399475f83ba0764369475780ca081401480c68ea7196431184568e130bb4293470787b613c2382c04500f91c0624b85128c07180c1f484dd09c211643ca82ae8c0717fc30186270b823f4a37fc43b08ad1bf626c84db20a51b5e1ff8fc48d8b19542f783a28d833a04318468f887e128233ec2f7097a02ac13544e386620d040194389809e02d217dc1d105f313ec36042218c3a191210fc44102bb0d7c244415b9d3e0ab204ac09501331a3c80f409789ea19aa04ac4e3053e02540a98091011e1a3c38986c50f820be43cb809705f61f8a04bc0950d1e054c271829f0d8a) (q (ReplayFast.packedGroup 6 0x16a237dc6d50e6a1bec38f83c70e5d1bee27b8089010e12d47e1873e8dab093425d85a98df60a3436a424d8daa2fbc0448083010e30d426584a50df6190c39f85a909661cd40ec824c98cf022404384a4986b12ec25b87350e7e3efc5f7c6370c86132a5f2c1d91fbd2f8614082088aa300b400d81ec801b1544001800d1f3d2ef617282eb05de3a6a5d9c0fd003600bc1a88c71069d2ec60de820696bf0e447b948b5888612cc23447b589a23ffc288400781aa001a294c287095e131a003c0070a511e860dd87b487a30f4463f8d448c771e8461f863b1881225e4fe8ab5023623723d0cdfb19f91d4e01b87528f3b043475c439580860e0c1ca4799836e09f40fb478b84a611940f5c1bf03d51e162788f290efb1134019476388f60d8a3acc1c51d291d4e0658ff100d91c3e3878753115e076c45a475383ae076445f470f912e22a40ee8898830306040b246df81fa0b0c09e46cd85ea0c4235ec1c705020812131c04f0159028628184390ea6143202bc06306ca2f94050805704c60dac1b48c6f1a69098e03180610222098c5f14679884e06622bbc17f015d15867f7843488ab067422a43d182ea05bc63a405787a2015c5f2814109ce1ab21e8c365017e0f5402b80a106d20dac1b28dfd1a1e2ecc0328ded0f16323a02bcbe50222015c131c365004a005c1318d0f0699098e63884e70f3a0ffc20287d080af0284030805707760ef461e8e671875015e1e8806117ca098c5fe8065183a015c15c8c3488ab036476940578cf2067403080f706ca015c22a8ee301b6033461e870f177d11560328061183a09f461a426380c2098c5f243d180c22f9409f8bfd04c72cfc0328c1d02220d9405f8025002e31bc61e81b31a0e30d415c8cb906ca0194031852119f60fd436684ef05a106160ce811f81ee3bda050c18500ce02841b28c6f1c5d028608f818517ca0d940338063061a02847fd8e0f06da3834708806704c6325c065806700c6349c0328dd10f0a1d8c6d78b5f1f160ae470540a186ca2ec408f8be5030a00e403380bf004a005c050814101ee0f442b082631a7e084413a8ccf0a7614f476c855f0b0e1e1469281b703f211ac2bb83b3076a1af41a8845503c209040c580ac8d7b15dc1a184968aef02fc0128017015e0d340b687988ac3019c1b280bf0ac20f3c67e43d1814203dc0a0806700ca0f446f48ccf0a76158c7cd8e3087a302840a080d500720d940338f491a7e0844667853b0a7a158c2a485870f0a34941e88ca306da32921e8c1b7004a005c1e882490732078422a834e87a33ac42bb40a181aa00e4033836500ca018c00b80231a3e34c4108836d029e34bc0368d330a7a15241318c6707a20e64050824104923a4c68c457780ce018c68c8dc101ee3e6a2b0c3af19f9062e0c58526823f06145f2806700ca15846c28d7f0f42360c08f8da10aee096c6ba820f017e019c1b286df079e1bac1e18d8a8aef368412f806716ce0ecc7c2411f80ce018c68880f700ca35fc088875900720d94012801718f6032c2bb877d0a96027404f824107321af46ba8f1d0a7a157c08f83e506991df603380631a2203dc0328d7f02221d642b38f9b1b1115de03380631a2203dc0328d7f02221d64010816d0efa05a416b8d89034a09f415c85771f351e865f281850ac2019c08880651afe08443ac86828f330f9408f456186ca2f940c28799177a1e8469f836d17c203dc2b04be180ce018c69845618296034c01c8067033a3c1c0d58f450572160c1078e310ac2370408f83e50f152ef63cc87a1030a2f94033806500c6379469780f71a823c1a3ccc7a1030a2f940a580d3017e019c03280630042005c0b6817502de1e646f28d2f194635ac0ce80ad02d2090416b8bbd1dc209546e18e031e3a06dc13c8f26977b018c0338d2f00ca37947068b5f0422164c716479997ca05b40c28799004205925afc06704ea09f4705479982de05b40a580d300ce02fc032806300ae005c5af877d1aaa357c68580af033a0ecc1d483b51ad23e1404483b91aba333c13a8ec28ec737140338d99041e36ba387c0bf1e851af600b8f648d3f034c0d7418580ce01845f28185186d15760ba80cd013d06160c283ff00c2019c0318be102861a7a0c2c06100ce018c5f08143022200842ae8bbd0d7a2fbc0b281851f821a5a35ec06100ce018c5f08143022215745de8b39017e005c76a80af015a1af41d984bd18e21e640ac870f0ec51af663886bc9dab0184033806317c2050c0888697186710947e0455d80c2019c0318be101ee15745f781a11e3e3b522aec03d00c2019c0318be101ee019460b802102ca05b408f855d0ac630ca3cec79d08161eaa76ac03d02e6047a619cf9b18653b2615c86569d6309240504e9388ca07aa73cc1b703ed399617881649cbf17041594e5786d23402717ce2f06d638e61b48e269c5f387c70ec36d1c3937f60308dfb1bfa0d9c61f4dfb86d637ea6fec061188137ee1b48e409beb07746f9c2b308b71e5422d454784f2151a1e8c0bf07a1371e1078f8a9b8b0a2c1088d989b7309141248c009b43031405f829499f7009400b835109720d325f2cd0f17ca139c3e8879d080a33ec2884c8f991e371a6a4c4db055d350615c8e2c9a7f019c0328de71b423792692cdc506da370a67ece3b06da38f267dc6590bf60fb2647c20f0dd5) (ReplayFast.packedGroup 6 0xbc439089db1d4614140ab902d8a16196430590088e4b0bc43928a051d460e340ab83c720be103c4154fff85e2286c3a08a0f07b210047518157078e10b430a841a9cbb324450a83d9145a39745044e1182321aea318d0211c2218c427d89c90ca63a7c81c8a6b1bd2075c4b24e4b8512080a52cc35f070918c627d82f10cde184431883d91ffe40b484484031c96397427d86531d3e26d452c82992056254a725cda102ae392c43850898c623ffc81683d909f63974574502d9642100c44a4fff9d6218c664884fb0cde17c457e8b0715ba0e343184e119c2240b47ff8c9109f626dc3298e9f2072296c14c82ad03ae2552816cc9115e221f437ec4090df938468108e111ffe42241ec84fb1cba13ec3298e9f136240e4816508989f6194c32d90390e3629c2816d02d14a938466489089207238441c684fb0cde19a4308862d08321374250415d888212340ae4e1189f626fc53182990ca63a7c70882aca113324427d89ad0ca63a7c81c8a5105320ab40eb8948a0730bc481c508788023ac23eec5050fb942161c6839c9e0b141478247dd8fba30e2841ce592011420650289f71426286c8318a14a0ff064c0cb80e1016141f600e8031069940e63c782a11ec20fe41439039098d41ee1fc84f0a07313fc81c5077a0ee41b283cc401080a102442f50778806101c5665075851a092a839ca7307fe293a838cb0f07b22bf25decbbd140628bc1ff8a1c977b41c45de840b13ed41c64fd8405142941be52e8405149541b6445886707fe21ea835d05705c53f367e6865ea0d3023417250678e621cb482c5065878e0f244fa5063871a0f0c82f5061887e128a82fc42d0c2a107282ec3c7099107c6171831304fe07c27f8c4f517dd32461a48335084a0bc41ed8ff119224164046905c992313fc29384631921417617282e7011e415a82dc08d011e0b9a648c0c51922131a82cc2f120ae00cc0b182e4a0af0a9c1548032a0ab02340458196a0a70b9c0478ea2a0a309fc11c4ea39d460a1c1734f6185423d84168504d85c61b842785049878e3b3a822c3c7081a3b3a7f8c4ff1fe140fe207840b10c940ce0d88312a05340a4189502d8532252c815c1d70559408627f84b911c91c5638a9020a047075c6f4501f8a0a35fa803c3c71f9d3ffe20084fb17dd3fee01982a70f093fc6153844709e139460d4846c8de3394432c84df0de13fbe26d8d4e9fa707746e14fc982223f027e3c1a902ed3f0e27d84f29f7f07747ad4fa783ba076c4834fa585aa0c4279cc1dd1e713e6e22684f09f1707740ed890c9ecb038c0564f618eb20b8a482c1dd12093d6615087069eab014c1a74f4582221d3a7a1c1d712cd1c5626d87149e7313ec6e14f2789fa0a842784f1f9d3e37a278ec4fb0a693c2e27d8a5f1d02262a783c2a105d53bae80386fe85bb1bfc16e86289dcb39ec37f4ed782320fa274dc5c11d353b5602a83509d630f647064ea79d3e3a6e26d82ac8dfb046437e4e95805a08e2748c40114d93a060ee8d689cbf03840564e5383ae2562301c4070c0538c682883ec9b07360c3144e2f85421e3c1698759059138b616982c89c23075c4ae452f8532141c29749e58a062792707c7950565383627c90229c1729cc6fd89d09c0704643f64dfd8a0614326fdc1dd1bd30a641564c0789f219bc3298c070be218741d082472009374672f85189b8b07741594dc39f9214626e0c2ed1b430a841724d998802046c37e4d8b809a02ba6c4c795056130d620086fd8dfa30d26c2c66f0b760abc30084e107d5360e30083ec9aff13ec7dd4d759f8e0fb26b5c049070935a621d8f5a8f5310ec3d44a439e020abc14c8a428ac306a42b04d5f9aba2b1c20888849abb102c20788609aab10bc748850a9a930bcc6474d4589ea13dc51a46f382ae1bca6a0c02f003e04aa69fc119055d143e08c850e9a6718b43204d3189f640c2697c3eb1a4f18043144d25850e08fc01883969a3f04140b24c358a1619642dc85fb1869346627083e88e2b1c542884d118a6a194c32c8e9f1a921432685c4392079341e31b8cfd8c86132267dc3c90991333e21d839e997300cc1548ca587c613c21f3c3d91f6217e41f3410f87c6043a651c05503d918563048614992f007c0f64c8f89fa149a63fce910a2131ee3798ea71dfd129e08d8519094e170426f82ae98eb13d427c8a1c98df046408d87ee98cf0714142823e98bf03fc0964c3587d213841574c078876129a0bcc4f9023605e25f7c66b0a212ef61ff840114051f662008403106d057e13b815e8aaf068c2ab47938a36317a3c6c0d7180d0d7606b835c8f1709ec775453181ae14c239fc4ed17791cd601f8eb08e0f1404383422584f60892332c0370cc91cbe02a878a8abb00f42ae471f81d23ce2388c10502791c0e0728f608c7f032c31f46fb85da0b92370c4ad1d351b561428e528d9f021404386f28c730a1c063424f878e10b2126c24d09f63a04126824f010602241d045f38916144a2d4c1bd0405093e27d8089010e093c25984b91f861e4a127c24f09f61e3425a87d90be6319a127c24f0b5212dc25e87931f7e10ec31c861d073e1b82127c0870106077412785af09f614622d4c703096a1c447df843b0c721874367839f83b61162126c24d073e1c7c25e85a8873f1bec36a8735049a0224041839f0bd618b47df873f096e)))) (q (q (ReplayFast.packedGroup 6 0x34fc7d281a71a9b13dc23649b7852e13bc4db83f49a7f1094205840f1a1e0fd4413812319f70cbc01947a3852e1afa20ec4a10f461072648cc912136056c0b18821084a2634274863105e2149c25f8337135610341e48d4d19f532460ad86e1130d301e27b8fbe938f3fbc22c477d88961df24c9d01f132526be0d3846c839b32ac383850105e241a47f08c33039a048c7949058931b0bc40b1850107b641320f8c4f703ba2aaa0c0c0551ec5058e0f8863102c626bc57b8a2909ea0bc458483d90302263453641818c6213d40c089ca82c726bc0f8863105e2414c0ab89c702c613d46038505210629a2603c401205a35fc51049c78c6207c44d784f51376285c3298e9f02c6271c52f4a6388023fc24e3ce531bd126be0f8815b0c622c0c318815b146a2c7427c866f0c022c4c328ce11112107c617884f714c626bc0f8905302ae058c4e389cf12fe270c4c7843b07b2141432849c78dc2271a328c2990ca1271e5168f3914e126be531815b161e41c40ad82f1145e13dc3298e9f1c1626366d081570a1719bc308841a83ab271c4c6843b0a0a3cec28586590cbe26bc31b853703aa0b6c26484cb01ba167a531c1f114c6100427b8bee94c707c427b815b14c6261c4e486530bfa38444104a6383e2298c1ec82f120a6055c20d86111fb5298e0ad86e1162d26fe30490088dc313dc29a86691ad2190c31684cb04860b6a0f8c631180e058c0f8898b137e141477541f19922298a0b1c2f120a6058c046878f19560a847b082870dc20fe411c80c709e200740d8851d025607c40cc4c919e7242ac50d4a6393ba3c2c5314c0789ee056c4e08b071d0228724d7c50b1c9e401240cd04f07d51ea681c85b68cf340cc06346038c56167472241818532194c74f902b12cd056e27e8c9102b606043188a6d0c062bdc2128a2905323f2435f460382b6060431889cb09f2194c74f8a291e8637a20adc18109ee056c4e78a2d03ba38bc6e18a7082b738bc301843b030218c4178905302ae26bc0ad89c3136226e41c687a882b713dc334865302b6206433c4a5b8a26123c51546039c5e0bc40c0863120a602340ab8163027a139c6038d4f0c0625fc4e1881b137204641ec83e68c07180c0adc4f70cd2194c304841b09c20f6450a81dd02b5180e50f887d157a2bc40ee81190c0519e650f8e47141102a60548678936f044435f48199d3e26dc52d81dd131a2064694c2991a7d296e74f815b05660a6408c8840936f26dc6948a5a920b076c4824d2983ba3c7a68cc157032517a603585e90d712bce32986bf0bfa3462307c1411a5117e60ed8af2830313f431882f119220604829808d02ae058c273813d180e353c30784fb0bf238341e485351d52190c0d390289c1b218455f8a4d21222ad22fcc5f9079233f62648aa79e3a190a2fccaa7102a26844cf8119201217e435d4aa783ba13ec553866f0ca6184420d84e102b52a9e42e8a49214a2ac2307c2f1154e27f45108a170792183c8044aa799fa2a9c4bd4d4f89fa0f6c1a2851306663fec24b4cfd99fa0f2426486430c96188c30d842d081a20d48028d2783b21fe267ec4f713f2396427e82f12012106c4fb83d7209a0d141999056980f0bc4289848f098e0a1c17184ef06ea0ff2579cde90f2a4012570c1dd15b7353c8024aab8ca63a7c30e861f9fa20ab22b8c5710c3d2a9e4c2897d12ee0f6484e898094a7039c0cc4a258dae33f216ec3d905b921e673d8be490df10fc237c50703ea11ba3d4cfb10bd71e8c25043e787d6349c37f418189fa324431882f10302414c0ab89af07ce17ac27d87a910de2ae4822887890df1ea48508c0720411ea6570886f15b60f642018e0c8bd728045128a0f1d56286a1f3c3e70bd61ea4529887515ae2bcc206906294a713ec1ff8fff214e2b7a3d4c4fb15562afc72386688bd7285c50589fd1d5628821f3c4f707ce1ea47da8a53078617ac4db8fd314b517ae1c68e470bd60e72529c4f714a23f4c4d647a989ee2ac4553838d0f5126be27e90a887cf13dc1f383ff180e3a8c7ff84f714a63f4c4d74ea387fe13dc7ff8a06980f3a8c80443e789ee42b485783e710ba268408c81dd1ba10f9e1c683e7180e428a857d083155142b64fa89f9104e0e3420183e6a15713dc77250a9884a12fc29350a790d6424452b50a582321ba2851c403102917a631485e906e142861ff840310c9427e073807ea13b0ffc16e418189fa18c4178905302c6144c24784c7097e0a0c29381810625426e27b8e80a13313dc6b44e478c12391a84bc193032a4256025812aa1270a242a6509185321b92847c05503cd42362068abaa103101c4fd4fb5905627dc20690808c1f183c30585370c2e13347da8430a1171834307865b0c6a143426b84a2a1130a3426550398c12106a810c4fb15863ffe1e18ece9d570f0c1ff8eab18713a8e30685fd18713a1e30d864a9cbb41fc02781969c8f0e3420e46318c620bc427f8c9120a6058c09e851305e2122c263828705c613bc7c383fc99230bc41508f611fc21b8483d46418c261902392c1190d7d18c68108c910c621c945038a13143e289c200903913be391c33083c71d0d396e32f863308dd1c9664886310e4a28741ec8a3b204228441c68c751cb51c968108631192231d472e90391ffe1c941ec84011d460e3420c860b20bf185c1274ea38802) (q (ReplayFast.packedGroup 6 0x84c6ea467184ee19c2846c0310052008c00e82f120d5420e0de8fa8a0ef1484292826aa0e73f04837c0531d1141b60298124a0cf08c4831c2e71cb33964171503d89f213ec415443d8492004c004858d0b0e078421e903ca0af023c1438fa098d705d40b78c6aa08b032c038503f850e08fa81cc4f90a69334681c8c4a9987316c661817119a140e665f8171198d40b64b7892103ba24326dcc1d703b228d24bac97513c6075c4c8497583b607644ba47db8fb61c4c0ee874680db00ec0364daf807601ba3e3cdaf02a21f1a6d7cc0f028e2f626d1c093190e368c601836b1b5d368e1228db906d6368a814c02b069d40860808124a03f0bd40ca500382a2066c3aa4fff838a11f41024fef8a121272036c21300d93f6e2c281ae86b70c6c1de835a9fa700dc0374fcd80363f327e8c5df0f1e0b527cfc05500660cd47cf4fcd805e0d3a0d6c0db03593efe220848b08d13ed60e2828504053eb668d810902790116022812a9eef0d9c7bb49c785120822378c6f109ae271a378c6f10a193e7e02a81ee8897112c1b084889e433c8440d8401102d3cee4e089d108062082790c40f081226e2788c4b5191d0886264822108ad11661f183fc85b710ec313863505b61162683cd0709413a5e02a8c92800f09d4003418b831a062a6aac0591e41346e0e382068da3023c04582650da1289623f8f868fa30ef418d83588f9b0f2451247c7828a346a3e1c0d500e10bf613e82fc8eff0bc4172476b82361d3a3aac0d31e211cb62128e968dd710046aa405780ae1baa16dc2db03a2087413340578f8e1cb402b877f09ce1f447cf848d0f86076c7d687cd0876401479d862b0a0a17043aa8eff19561daa7d6c4c10f8d3e7e3e3806700ca3e7c24447c79f5a1f443e380570efe1cb47ec87c30872076c1cf862b0b823bfc3b58cab1bd21d527d6c7c71f4b140c80d4f9f80ce018c6654f6185a213bc1fe4f57890e34fa3c6c3bb0f19061609f81849a4b12bc6924735819e1cd2664c4bb1991351627d8d449ea705bc7ab474d80ba1d32771c05b1dc50c160cf830497bb083c5ee4135828a1e341b48569026a00440028f9e9aeb13e46ba4f1f89ee14d278ac2930522031a785c04500f53bae7e6850c9d9f046c780434d80a60d32751ceb31d033a847804e7b850e058c1738e5982160592729c1150f4d15ee1ec811707d215ec7594e4f861e391e141900e9a5b0bb41884cf999f230bc0a08d2c9c8b09bc1368291047d38be024807c9bef013c029818e9b8704ec1b183fc859b04ec1664da795a632920afc0cf02bd1e063c0840b081e1a523c0c6a108221e02684c3d907d526be6e189ae9993111c0f1846899770a9475c4c419b9631041078df09933088c1254bf799922fdc6848bce9927024465d4c87990e37dc64c82471b65321e64382430492324a643cc87048a369a706c27f046d353e221846900aa353a705c1c1211d38260168fac99770c7c0194be397c633445ea81451975344e4ab81f515f12f8e5fe8be30296344a5fec13f02822ff2195c32b0721370e837840b1b8531d627d8c748f1703e47bc8f150f15370e5238a4b0802293a6dec03b06b9362656984f0993f00e403749939326301464f8d949aff075c10a4d6983ae3bfa6aec2c307f9353e22184b11e2611a2569c2a31a9d264e56989929a9f0a940194d3f8512081267dccfb10b6103c5594cfb8812100442f4c919c0e38dc16c8d6e984b377c6de820f185d301e83b906d211a2bf2569c213041a3052554cc311c1229c61088de0939f0f8c15284f0936f10941ee803302420fd24d7d07314c9264e6e78c9f1849003602f800c931b014c095410182023d4a3f0c4f91d9d1e4614d829914811d962788753820e0ff23a4c1bb0aad1c2e1e28fce8d57028c0ca46a987920f1c55440258e1608c422184b709621aa40488391004a1aaa385c4ff096e398a355c4c3018d1aa617b80a3052609aa343c82b082227da318c631080a102440a4631933e104440b445b88b60ab230cc13d07f9182e1c28d6b1ce10756124875282c70a1c171415b83aa18c40b1815b163a263415082a7a03a29b20e6c42507e9058e4c681cd03aa18c40b18425054e103c6ae8fc11a1e1a94091832f20ad0a9e0e6898d054213d40ad82f1135e3e920e6c63103aa056c51a8163084a26dc0ea815b0c6228d40b1842507b607341fa876514ed07560ad898d052e0a840ea82a7145a2c844e78a7103ba1d2415642a783aa263415482a7052e13bc0b184250d0e18641fa811102461aa4305870b0e1a206c0198411065e268a354c163131a13bc212861907ea048c34381d5054e20bc8338411065e27ea30cc61902c610944db898c8c3326340ea8687054218644f0468782b60754517909b13a107564c682a9054e13bc0ad81d502c6109434383f502461e4481f840f065e1aa435590568f231f8c3f08895006610341978ad28d0f26340ea86870f220a8414b84f70a32170415681dd13251e4634381d502b607c44eb468783aa26340ad8a3b0542279c30cc4f7200507564c682a105520a9c14b84ef02b6324469f8163084a0754205840f1a1e0fd408881230c161a1c67d88148c1707746c4900483ab10ec17882d720a6055c60381d51f4a069c21786170c32182c32d8791083534fe0b18c91131a0a8415482a709de056c1789053011a) (ReplayFast.packedGroup 6 0x312c1408be1052a0bcc6a184bb092a0b4c628437b86f62ebc23583bb220e017c14184c7093e314c18185df018e313404681bb0aae3112181c27d00c6310c0d282b918a20c346238145060617442e9856721f602ea1bdd0f9188e0dec14190eca2230c743b18c5ca21f0db462d510781ae036c883510d803e01ea885d015047d442606c80d5220f311c87c8bae91fb31346248c4f04ca090c47e5105828e316a881d0ef040944067da80871899094e1298294a1ff09dc62780f11e5943f614484c6a1f7002c09950f998ba039c73650f781e2316487ac3bb21e70fec62a4ecb9d9601c278dcecd1e3543c60a2813d188543be23e8c5c9fff31641bc8c5c890b1214278437b8032024405e8c5718ba01ec1c18c5906f63ffc62a50ed80c203a406350eb85ae05b40b450e9833e09dc2ec50df810e09ec7794fe99e523fa27ffd0e301b6017c1dc80891f3a313c7ff90df1de6067c6294fff84e209cc13a8c4d1ffe312a873c0e71f462ebc87182130076439606b8070a1c70d9c62d50e1858a314283cc37700fd164e6218ffd0b253fce1098c489e772ebc1b58c5a9e431c4477acc450346314a2bac6730aea3fca68bc3750ec5301e6038cfb99f641e4208840b10e532b6204840f15ed31960a4814f02a232b2630c0d31de922ce459824704863192459cc61048a345a457cf211e751f9e3f390e11166046445750e1822a045c4bd47e7902e1f9c08d8810a17b414c59d4f3789fe3cda85bc05506a540be065902ea0a7013c27f8501063e42f26a1d019202609b2661c04f216d239e6df8de1041e30c2460c7f311ce046446047c987b21f2420c474181d201fa1d3c3a70af11cae17690528d6f046c35f43e987b2045c1f445b38e561adc3908741071a16ca3b4c3d1198516ce048808b011a16cc3b48d4302ea31ca660c08b011a109480f47698122022c04685b319811d863b48761071a1dd2372c29b0dc917ae1c685eb083141a6123824519ad398e17690689a7712f4731438b871632f263bcc771a7605cc66250df9de21f42783c2f71f1931e6047808d05423a12601c17318f11bbe3778bc497732ee46018bb504862eea601c245048e300a610c08f011a3c1a600c08f011a0b9a2d1c08f011a168a173c2ed05cd2ee65dc8c010492308286ec031005e0aaa33cc2f70cf1436e04780911ee5436613690d781c602ba170c2e109e1435627f85011ebe2e4a867cb41219e2eaa860c3692181434e41190d1907e046c3f550c1a1822e8a867c3691745430e0b686a28f2713a428f8029011e006404590690f26025285ac0d701aa2e5a0fdc1b7041e07ea38bc5050e2d42c680e89e09f4f246451481d912fd3d0e7d38f4313952d961bc849c8143147c050814d029e2d94204840f21622cac1898e8d21862d82858d0b52161430e27f850115ee255c0ed8a14a16b039c86650b18142053c59a830d16ca102420790b10a022854280811511c542c627f850115ee255c50a81db219d2d960a7814d022213fc27e8501216242d44af8a1d1606076c86181b116ca0c3486690cf965a07a402a81ed006206fc33e8352a19b012473850c38a3a147c8668198a163430c85850cd9e822caa5b2cb9d16ca2cd40d88e6c8143028427e883709fe22446d6880e814313f428080a110561f6441740a18a024334050871b100519e678a86788143100486686a10142221a866c4ff0a02432e43a8401110943263508886a18f3cc43e850c584621e3a861c4fd0812046408b88c4a183015485b50bf836e07e613a81f8a17b0ea41a950bb875e3eaa351c0d10fa20e6c35150b9834a047a85bc4ff0a023d4285ac4fd0806046451750b395f2103c43b50b189fa140450e887b022a23a2857c4010812221a856c8e902322312854c7f511d2100c47850a79126046451c441d871a1072851c35f093942862118f10a13b3c0c6bf475385da1d4a6eac2e11c924132444c6130b6d1d4e7278d2c8d4313044448dd510861a8444288070bf220ba16dc28b05b511d623a847b09e21d4c30c4f938a020bdc7c94dd58d4222144038dd5105e42742608888a13b1a84442843b200a1884315862d0b823bfc42882ed1fc20874251508f83b240127b5c1dd0de1398600e8f6a9bab076c4174c6f80a63f0238dc1db0de11a864038c6f0d42144c44546a18d420ce425c834310e641e428886590cbe17ec29b909d09951a8638d888b0d42191e27a86468e3731bc28946a19baa217c403844100ae1a8463784ff051a206c25d8cc919ba138c02a833103a220bc35080570e3619642dc8cb91dfe214238dc51311161c6c4e788429bab31bc4348365078a0f345d490251ba9369e25d846898df1234245885f100e222c2318da70a22196432f85fb0a6e31bc84e8dd58d3221a2637c48b111612346d385110cbe14dc42f8c6f10d20f142684c6f9baa0f5c245888b091a118c6d385110cb217ec730882f07b621cc63783e89bab122c4458807088212342318da70a2219642fd85b909fe13c414b8dd510d24284211908f10e54286741881b205620ba847c42710fa423c3f7509d89fe0a3440d8e831cc6108c3f7887310fa423e1ec83e9023620ba6eac48b111612346d385110cbe14dc34c885e9b4f217c83c8873068621a41e284c90a6e0d544174c299b4e00ca608cdd5185230426eacdd50422083c6da4dd59b3a))) (q (q (ReplayFast.packedGroup 6 0xda4235845480eb021c3978c4c802716445d78ffd001b05846258253001a002400980ed188e03242c88baf00b201d41078c4918a6067c13e85d9010e3134142900a84a7002487b801280eb05846258075056a00342e78009002603b4623825302c2312c0068ed900ea0ad47978c4d0026402c624879918a50a160b08c4b00ea0ad400685cf0012004c0768c4704a70b5c629819f05f901d6075813c801b316c0048591175e004c0068c4b0a7603c462c80bf017a03ac5a2836d0956312475f81bd058e3fa2006c6050a76002400980ed188e03c462c80c90b222ebc03a820f18ba31246288c5b06da05442158557082600d41f2872f08ca31347af827918aa0eec6a1800c80eb002400980ed188e03c462c80c90b222ebc62d836d02a201d2009d0f3072e094c29d85db1e76313c0b08c4b04ea16445d782111db203ac62c83bb06b2004c0fb82b50279094e2c88baf001202fc05e80eb168a0fe462d836b095631241298e771fd1058607590e102790026004816118a9094e075813d05863142004c2b704a60a1462582750b222ebc108910906d20eec0048c4d011e0a1c06380631886154c33d830280130024629430380b2156a004c285189606ec04383bb0b222ebc1b4825304ea084488480590ab60eec2c88baf06d2094c1428c4b04ea084418181f70b2a3b6429d911300123e42181c1a50e95094e2c88baf189e3174181825318960a0423f852c84a70de462c8c4f0606019c12983b918ae0a0c77342538bc6094c6268279010e16445d78c5106f231648838c4f0606019c1bd80591de63bec3d082b50506031c60081528bc731446a18c4e84a716445d785e3041e094a2f1cc4f0606019c1bd8c5d0506031c23d86f486f3313c62e830306f20f52181cc5d06060df41ea4531897a3a0a181cc5506f631641818c570bc6313404785df1e5a312c0318c430b222ebc2a990130a61178e62a837b0b222ebc62c830318ae3c8c2f18ec7050a312c13c87a10e9214c43a5c2b51e42310a142c28518b90c0e62c80911e5a312c62a83bb220e16445d780590506031c1818c528e930eec2c88baf220e01646288c531a860ae486f8efb0f41199e2578c468b130da4872437b9efa31742c4837b06ea31521bdc39718b20dec62e458985220e5c62c8c5d0cce0dec62a41e1841e06dc01d90e503c216242a1466788d6019c063802b06c507ee0fd859380763b2a2c8c56d18b9094e6278c4904fe094a2b6c049070201f2296c75717c203b462380f118b212be62882b5058a310c2b68c52895700ec064855700e2311c10980ed189d11e662181a50b2511567c38c54872f0efc15bcb4320810a16144847d0ead082e18e8d16821f03c47c284bd0529042625b826e81d72d14017816118aa043c622810b021a03ac1de8c5709560e5a075c10f188a0424621911b01ea008401382b70416031c1428c591f463cf40758c47189e2ebc0a28454850b0a1423c8c46850b058462a90e3050a43e45d781091886446c02d82b72242082c2a9855a850b0a146258021004e11e462390f91c8e2ebc1088c4e88f30adc10591210212310c88d80f5033a441476942b7856e44241418c4e856f0a1462581091886446c07a828718a631340d282b91e650a16142810f188a04340858478850b44641408c4f221204246218c53034a0a146268087056d082e01780870112313462b84af072d043e0878109188602140b08c552236008401382832242031c87680ed01e22ebc6238c59028a0eec3a5410f989e314c1059109021e312c0848c430cce058462a81091886008401383bb018e31640758fa3175e3b24623420ba212043c62581091886058462a802f18a60ae429683bd18ae130c1cb410f82ae43bc084802d0512043c105452d8212310c04281a101ea446c2964553834a314a240cd1718b905860b091108577289462e42b7a23603d4016852d056a081a087c2a5021d042687981090512312c1418c4f2236017488482b7020a311404282bb0aa6105e1de83bb18ae399c62c42bb82120a0c0838105050e0bac6228c53189a0b6400d80c1189e0a2462582bb11fa06ec62e802d0b1608941208e92857708447388bae856f041477a41098212314a0b0c37518b904260848107168a3c6c8908105188a44746258109020e00bc2c8816118ae3ffc1cb4161a242041462281a3223a312c08381090b2212042e98edd01ea00b45a18b450e92447c62682d91e9a13c40b082bb056e10dc20b474980ba2d1424f84f1095a1d227ffc05d093e12bc3a4c749189916465a283fb18aa3ffc1de8c56890344840828c4503464474625805d010a446c05d90f5005e041c0848105188a068c042911b223a312c02e91210176009c01080c70b2200b45a28c591e6a03ac6278baf0422120462a83bd18ae3ffc2358547189a12bc88f4fff898e12ae25584f089032d142408fff06c5448601080270192031a79dc3651c5e3cea88fc23f16ba08e288ed0e1223911e65a284f108f2317288ec02d0405446e8878271223300b48815117890613c288acb5d0eb20baa887cc4b202709f46294f1ba08e31722b6c1a5028a15b478d8649a20e443c037456d834a0024002803b026631242b690130bae11ac324848718a9350e629819f1a85444e10887c2a1f70a0c0634d43861a311a2abc0d302a201ba1bdc46b06f6) (ReplayFast.packedGroup 6 0x189c32c850d09ae115a36bc40f18fe3ad2350c3230a2919060ad85e9897a23922c3c28b001910f621e8a2d0b0e28ec20788348b0f10f475789e70d4228042c38a1b066e283c516905d0c821bd22c3c43d145a100c41a443d887a3fc451d443d8b0e230c36d842705ea10f47ec8539146628dc48f84f7191e12f443c8984887b20d42c388c30db6280421e8a1b145a0f2427e842705ea17a42f3861706e210d40a58d748bd328b436b8f47146510f65168a01079220d42c388c30db6109c17a83431466247c2f4843d191d1bd67ec8539146628dc14e891e8b0f161c30b8a2d1d6a20d22c3c5872072286a2c3c6db0dea0d0c2c346f5945a1b6c19b8a010792185c21a81a910691b6e5168a0f078e3ee45168a0f078e14d42c384f514763f641e68ba68d4328b420688348d1339241fe41cf83fe073a2c3cf1f1465142e0ac850a88df4004286441b87b215bc20d81111a3107f627c81fc887b12f44c2429d887211ba0efc4ff0d11044e245851680bb08340db805d049200fc041858d087a15242c3852b1e7e077c14e81130d7d19ee04d8e4d04a119d627b84f91569187e224844d047d13ce27988b318c50fce1f9897702223c042df86010cea0f6c4cf861f134519d675783f305ae13f4319867521ba0c9a33ac7630a2518ce1fe80fd0c31187e40a81110d7626821f9c99711fe144c4bb83f31b5a187a1f9c6750b7e18042de86331d5e26244d3849710de26a425984fd02221c241f9899f07da18144d1467592ee3abc7a289888ce3383c7ef4667822a1ba232bc4f90f6d0c8e1ed8fc100a60d3c191831d07fa1b7c383461f8916123c4d24615896a2392302c6050c2a187c457464985da0c3a30fc4030c3d1886322862508dd187e40a8491091e20743fb881f1d5e204c6cf88108c2b18144cf8903115e12442478eaf137626f44c584390a0e07d440b897b03b60e7c14c86210c56170c2e082bf02860ac2302c3ff081a205a2f1c4fb1555173e0ee86230b72187a2c8cf010f2a1bfa09ac3bb0269156e0e284531d3a1ee222dc29b08b5154e0a58f528a5b11f44e343119c9e0c42279c093116634541248d22895f23042578117023620ca257c877022a2862255c0e1016512062ee853d06b202dc03744798446418222ac4b71a9110662798eb2882f03fc0b2439781c202be02580ae86f710bc30a841886f312c42d2826c864b00c4182c287046d0c0e181830517ea083c6bd4305842608345f943039ae62fc41088d7085fb011c03e42bb9b821e3c082901905a10ade70d8e0105b2359a142c4110d41080e25e826504de14941778d25076d07de10181f7161a141453384c509ea19543d8805709b6135c31a84a3043a1e3c54a8223138619e4475887d143e045435f42538eb20b42110ce6505c5080e2818b0a83fb045c3db41f78a06130458541c5805e007c092416193a20f1c4da4139a15e42ca005c00b193632241218c948267148c18740f3854232ea075ccf901d632dc0a78bde81d705240a18bce817310e411040758532394a036c5bb2045004e0948bf6801f05d4338400d85ea0c4a005c00b1bf2091c6da400b849209146d440098016443c0068c47001602e400480bd0b222ebc629827721fe313c62c84af00250036005800901da313c13b8c528017003400480c90b222ebc005800f00da312c23c8c52801f01d46278591175e08446258075189e16445d7800f1fe501d603a800b001a310c0048591175e03c40768c59188e01b40a28c4b18a60ae462d842b108501d6005841718aa0ad40368c4b00ea0ee462b8325090101d60068c43001216445d78c591f4603c46238657189d01b620b8252801f06f400480c12205002e0068c43001203242c88baf00b2314c0d2800f189e03c40768c59188e05140058c4b0572371c62e80751891002e0078c4f0016314c009c591175e3afc624803b0012003462180ed188e05140788c59034a032402c8fb5189a437c29f8648801f002c2c88baf001e084c108806d189206f4625400f801203242c88baf00b200346218c53034a004c7798efb0ace03ac62582b901e6003c09c40eb801616445d780eb007631240de80090182080a075c00b001a310c62981a50b222ebc02c80090192004c2ec853b018203ac76f90f1188e16a40998c488027002405f80eb010e02246268c57002631240df8e9681e70ae40fb406d801203042c88baf0422080c6254013801600346218c530b222ebc109801318960ae436d4013a202002e0068c4318a6069400480c9017e16445d780eb056a004c62581fd010e02240058c4d18ae071474b8c4901e631647d180f1188e313c0a2806c81e703ac0438c4d038a022462b8009017e3a5c624800b056a00346218591077e058462780f3026614ec2b1813882670a14004406d82663b3403641fd856a003462181a5001203242c88baf00b2176477985810ace07f40068c43034a00240648591175e01640758c591f4603c46238c4f0cea0c1462290eb18c107f60068c43034a16445d78059001203242ec853b017e02f40758b45077e058462780f318a20b040fe8c49050b439c129c2bb18a907f60de8fe882c300242c88baf01da199a009c2b5001a310c62981a5001203242c88baf00b2004c6418dc70422312462e8c4f01e2316403ac0750bb23bcc771853b1df60014007806f03fa)) (q (ReplayFast.packedGroup 6 0x2ca009c0130c711ce60098bf28e4f004c628432180260c82391c01313cd014600980508e3b004c3a9471980263b9a37bc0130ef91bbe0098e968dd7004c87d4679802619e2373c0131b111b96009876e8dc7004c65c46d980263f42369c0131f3d1b1e00990568d87004c83546b580263c52356c0131c8d1a6e00990588d2f004c649468d802626da341c01315a519fe0098ffa8ce3004c3c244e38026138a2efc0130bbd16be009900e8af7004c7d7454f80263a62287c0131f41139e0098f34818f004c0634033802600ca1eec01307b911b631b862e889f36b43ff44198236045c413431185a611b452542db897a352215ccfc520bd049e1a5867501d6049c53d8ab510b627dc55882b915b6267a15cc4fd1a76235c20c8ab2844b0bd42138f10824f049c1a580eb044a0c4415c89f91342217414d811903ba0ac42de86271fbe2b0449f8ccf09822b0a15cc0eb1cde0f6433a834b01d6049c1128311089e0ae416d444f85a60bd42138f11089e11b433785190c0217042738e111bf62052273c9770dc210f2236c9fb128217e4565444f93b2292c372883a86232afc4fe886102320c4446e857b158d0c4600989a50f060bd42138f11159e088c18882d31486250c2de81d706f716b483a42259502265c4f5884921362a1408c81dd0ce21304541412781d613f41a58d3b044a049c27e8d3b07b20b6c33a82b885b722ec46d8a0f0fda046432b42b987b2142a112c4fd1a7623444f586b705323abc51e412793f2230446c409d813a4012075c0eb024e08945018dad128d089633a8c0717dd049e55f8ad1210e2b1a075cab5157627dc38d893c818b12f4055826c817f14dc16d84ca813b16bc315406780260c42032ceaf1499018e27880578026113a011c4b70a4d008601f8247037202742a782248027139c00986f70da61a0c68780210dc61b9c28785050db10086033806500c63d82009c01300ae1ab46878697210e1a6a009c0210026015c16a8d0f1956008c38c87430e461c9c20783d90af61ad4213871d017e069c375837b0a060e3439c40bf884e1c74292831305160f1c3da402380420b546558d0f00ae008c3d58061881e3fc2011c403023230d43bb88fd0f79008607580571a1e1a5c35684010d3631b43ee868c8027343c0094017841a2cba009c46d018a02fc03280630042005c00981b3024e19fc6368cab004605a416886c709d23e1418382951906077c25b86c30dde0e2a009c46d017e06cc0108017024e0194031806105aa19fc0098cb719ca0ae467a446d88da015c3d58bcd0d5a100c0d387bd085e185c2fd8e110e8511b65e681a708da015c20089a888db13d402b8697081e11b24d4c9a90a212f3617a8021179a425c16a8d2d1d711a4e0eb82f88047005c011869303cd2f3600b802102562f3417a8199001a320e032806304be149c63fc4e905a12f3617a80c5017e0a5418946c780ca018463f86c7179208345e646c7841e084c67146c38d8e1b0c38d86b48d270bcc00b80230ab21a4a377c017004205b40928009018a019403080231b8208fc132830d19a2083c3774c7f80ca01846698bc70422335a63bcce3179a083c66b4bdb8a0a3baa307c60f19e52f665ed820d17b131ce0a781491969318e5dc8c87029213ca630ced90a76444a62ec3bb06b1316e25d8f928e7310f4260873898b312f413742cf887240ea15cc06500c60ae4167868c81d7018c0308021002e343c09580ea98af10e472d4c5584263072355c1b10d55314e27b8d0a98a30bb482d8310989f13b427790930911313614f829b13c1312e086907e98933c3c15f4c478cee0ff2223c447037a11a231fc39b0c7d31167a18fa687170e2c63b817502de31a22d7c5af1931310e0c7815b1d7130a6179826e97832f0417e4bfd810602246394bf7865613c25fac0f304423ae25f9c3fd199613bc19047c9871a1f22190c32118512f0602381bd178207b25efc03d02e63fda5e0cbc1008e02f47384bc1851216a40de80471e6e01842718d3f0906273a5d7c43f0bd52e9e1d98faa968b01340f64b4382923c92175c2ef04623d3a110c22105d518e60478638800f0da40034b0d8a023dea585c2ed05c52b6e0ee82f8955741a40044a9582d6063a533c605137128ee4968935080224a251bcf03043528ce6c18456883304540d48418937f056476789bf0b6d28b6827856e8af706a4201857a944b28b45129081142928b6413882f07fe20aa512c40d080627da50dc3431779283e20183ff0fd913461e384d0940313d468849a9935219824f3cad30066114438349c3803240a24dac48d19b926a630d842e934f051c5e0498586c6332a3d4c1590f523c024bdc05508ca3d7a48fc159022a3a040bb48fd996615ba475c8eb215a045c08a8a1c91d721ec3fa811b106d239614d872491870a6c0ed8ada9183046c69848b389f213ec48a487d86ea11a243cc27d04f63732320c40b13b1185630a864085770a9415d483585de419a40fc2f52065205e0ce8c6082bf068c0af43d581e20f523dcc48721f91ede0658fd28f6300dc8224397830e0e5a3ccc17d082d039607290ba8aa7034c2a9479585e639123c5c1a30f151d660a18bfc8e970a8c7cd474983d207b40df90768e5f03847d5470989ea13ec513457781c215da028c0511d591bfe27a86528deb13d436dc6550a6a) (ReplayFast.packedGroup 6 0x341a236c38d08d90b7e16f8fb1043a0e1c7b9446d8d1e11b44374d4d878e37b26a4c4b3040e14b42234c419be2372c620820d1efe385a6a1c28d08dd34f675c8e5c9a5f10b474384ce98971034625477d878a1df2692ce611e52114a521c391096121a64348a428b1300ec2c4427984f609e46f143259556335202bc057064a00ca691c4570d4a103c3e24d1989ae3432507c5030a0a283a68bc4110816432268acd2f08ad3146279814117712f7e5838c5115250e3e80e8bde864b0c941c74d11a1b2099a687c71304461dea617ce43185d343627b8f5a871f0e3c7c04cf98bf61aea65dc26504de12dc8854c95864e0ff2219c3c90865291e33b863a948b32ec522436186c2291a36ecc9506a1094604d825087170e2c36e4cf59cfe18ca224c4490afd1fce0fa87f28aff32942bf803299e711243834ce3978e08345e446318c622704203882099af00bc1a84cd187920f144a54ccb9996203c205880699971044206896c985f2abc1e38acc831b06340064a4390b20f1c42f438b8716083c5214c2b985630ba434c3c9078a21a265dc3c714950da61b48c149973377c0a48d1c985f387c71c8c2e86d337641b48ddc996f03b47be4c5598aa358460782111b6531566e98c551b3532d602983508c1f32d4108860e996b33b40a08d20996736dc1b48dba995b365464582471b9932ae6558c1b06ce305a655c36b06da379264dcc1d1bce0da46f64c95863a18ea649c0c10365320e01c8037001130ae6418c2d06ce30aa641c36b1c3931b61a183cc897312e45864c31986238a41b48e2098d7254c1c6896498a3088c4e04c4f81de0f4a2b8c283098d05561e481a900d6045c21a857102a9312e1e485608c43188482e4c0386ea18ca519c439146529ee37287dc8def3f9437b86e6947740742848ff117be29ec6d68a3a97fb0cdc0324bf3948a102c52a4bdf9d22297a5e6c6230bf6115c26e83ea968b023c045826c95e7035c0374ad38f9e3e741374ad1905610044174acf83b637a2529c4410e0d087e246821e936301fc3e7870514a522ee1e489b08efb0f24572441988321df445d47bd88821ef2355c2f30d552b2e0688bde958f0d948604ab981b62ae209ac0d302690a061f88280958702145fe4abf89ee194a03ac50500e9036606c90e883f7083c0fd452f89f614ba55cc3bb1eed2ad62598d4e8d87416c3614a8580a60d4a541c35f07b618621a6c4f11e520fc41a649c3805e0d844e1428588160a12540c52109e204046254a3d947a1004207883e94f7278420089dc94df06a421a421f9992392c10f4a4d8a0a140c53a4a4789d2313a521ccd118d6300c69e49e58a0a279251ec84308122972507ca6f080229824feccad219527ae1af83db0c663f024f3c02f13870f8430c485d90ba099a4dbc11b1c61269614c86b693430384135494585aa1c9a4a1c15905bd24fe25e8b0c926f04a400447c982321f223d3c5050532046420487a691ff0bdc0ef4205a032081247ec1d10e2923761f18dc291a30cd4468469182321a42140c10313190816102828104cd236e06083d291a311041a483dc918f0f4c0779011062523068088ea507a5225e6e1812490c304ec168485d9b1609aa3f6c3490fbb1a0c38347c789da382c23447bd888a26123c5c1730f151ed674e81008f57046c32b468d865e1a32058c01b01611e1e482891684a70a840ad82528f0b0a84129cdc10f1e347c12947778a0213c23b7cc6f00650f7628083dd0dcd1d4e179826c8e73099c5a2826a8e5b102420288268d4304ec39c460383fe12222bfc3e10ce112d61ec88191e0111d668f82d0889f180c5f2417785da37543c740eb8a021cb2032c0eb089e019415a85010a260f6c23a8700812b0aa430c406581d6113c04a806509ee12d40bb82d30a2905de41d8a4b13b206a408a85190afe05dc0ab86a1147a1e8c37d46a1822a40c225aceaf118d0196032844f896a13dc22785190b821bd44338a03022a0acc0ed8946896b025446e8ad113fa218408a8a00889f025446f86f511b90fce1e3904085b740642584095812a03ac2808615089d071e60086b4812b0bd407584250a02149c0e384b5044a0b6c3808eaf012a07a41da83df0e0a3b441f987530d421ddc3e3876f0f0706c438e43df884a0fd41ef86748edf1dbc6bc81491a191dde0eb81d913f91dbe3e38bf08ea7250c4888937128a0a6c57046a190c2209c41d85f910c912d60758311038f03ac1ed875301d610940e3901f089e1a840908eb8838f03ac22786a100f206c43a981211a8a048c17a84250a02149c25a85311ec60ccc72a81c70f063b943c341c781d6140401980c70d5a071c26284930016304447f475381d6113c17a84250a020ed429346a185ea10942808527096a415435083b5032e06640d88eb91fda13c474e871d898a031a350c2f5084a140429383df076a19d675c8196889f0bd407584250646270c0334311884a1a82062c2f70189049e12488fe81d703ac0938c010e3a0b4c1888ab513ee24f452381db0532356c2fc8ab709822ae2188c12701d6300438e82d30cea1dbc3a984c10f0a0c44512877686231df41888af30806113a3c2c9fd112e1ba4526477d8832380a3bbc9fb1176209c0d48d4c8edf049c60087530982131433c815a8ea71c040754743893a2eb231cce4902ca0aa482640b381c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4361798066800f0eec00340f3816619ec36d813901e604341328f9304be095c14983d302da1bac36a808d0b1e386c6df8e291c02359c65080d10041163e059867b0db604e4079810d0a120a4c36c82f50dd602341328f9304be095c36a86751ce20a2c15a847d0b1e400428684d70996190c3118d2284cb1b6c09c80b30cf603cc08682930506142436c82f50982031c014808b057a1484722410d89820a0c17a8295097e056c0d880e301d61c6c0cc8c43031e2a5428e82a5021a445c16840f382720a0c33d82f50ae203cc25b82650d5a15ec047826c84cb0a4c1418f07018d03ce36d81390ae214240598495050619ec17a8295204e06c407880e301d2019c13280f30e3603ac72a86d481e706640c78a950a3a03cc3ce86bd05a11c6e6a08a8484cb0bd43c782a105c612a416880eb07f60e141a54139816619ec006881f002604e426284c10af6031c1328019005612fc0758352827302cc33d82f5103e00340098509092a1b446b0871b04ce099429081871f8204e238dc4bf01d604e2368c0190da119ee27a867b0e36195480d853709ae140c48084c1208223344a8490192d241744a748bf85e6431463c878f054237041148e490d6a36a4263826f0a36225e88b8b5c8e37225c38d88970cf622fc21e843b119b0bcc27a8647206a0a2c10e831304ca231e649857a917f13d4260901b0a0628ac1f98a0c912f1b6c33d82f3016613d444b88bf2036140c32a8a011fe2028429b88c7098a191c14583130af61e241ed8cba918f2c6482e8aea917f0bcc8628c790f1e0a846e086b50452004c7248da90626131c073826f0a36411c88b8c10912f22fc41886d714511b6e27a88970db602cc4634897912e1c6c44b88cd215610f2466d01b0982279244bc0b3203a3fc4536840f108919ee059867b112e1c6c7b58aa71201225e27a871f188a225c1f98912912f1c7c27a81d907e625e23cac2990536248a33dc0b309ea19ec466879512ce0fcc4a64795816613d43ca88970caa0be429b8c4503ae41744d947958f2a2602466c2ed0f1e37046ea850113fa04a43c48b548cf702cc27a901b0a0a295c49788cd132225d4146867a918f4074497489793321e5614686468f0b293480d471f9a32406a23ac4db0c8616e481543ef85ea0b5418742cb96f22e341078b40846b14246038ff0839f04ec16540b3816608d40e783ef08ea11042468341136a369c0ad852106620cf422082f509fe0af4373868305022a0469e4475839e0cf409c43ef839e0cf40e78235016614247f88139088212344da8da70712148c3c288af02ba0d7c11d88c7070a1c7c00541cf816614247f881cf180e1e042128fc102421b920e7c0b31fe208d42848c0708ea15c40e782931f560fba0e7c5710882409c3c281ce88eb11d425d82f304de1cbc18944758a1202cc11a8ff108ea301a372c349066a29ea23ac78108ea29441ed87ed0936148423483350692370c372447585420bb452984748db31b643934675884a006c09186748dab109417a830d203e06640908bf487df12ec179826d011e110427f8349066a225c341879518ce40541f786d497b70a2c323458f9bbe30946b28dff0b1e3862528c441039f234411d81ce912f08b41ee41cf8546073a23ac2a11b820b8c23a47ed87b63f0463781c5112d08d605990db088608d419a87ec8dab3e1416442358886436c25980b309fe14247f882350daa301c1a0833114a21a0c14182f5139e0c841bc898d196e0a5475c8d068dab08d486d8bda846b12cc27f84291d0614240598ff1180e0d0419884ff21b6110c341823509e22d7c36a8d8a846b1e3c11a832097b7207c6b04a51a1b61e3c11a869a948b41ec16547dd88860d2486d83350fb91906137872f062d05de0bb8dc0816740740598a45084a3fc43208fc9140119064f0833d0c81291680e8a3d1fe11a6e1a083310d3525464b583c712a1263e25d84ff1d0502ce80e80b309ea263c52e83f314a1263e522901d131e298c4f04a45a03a298c46549f58802093a4c7c11b1401206608d88190ed502ce19e80b292ef03a413740b3816612ec7f8901d17e60bcc27a898f078e25da4c7c2f309ea292c1e289778caa3f3c2f7828b04de024c1d140b39fe225dc14584f50166102c80e8a451f9d02ce1e68db71fe225dc059828b13ea2f6c4c78a551196292c0eb83c5013632125edc5050a1a19642dc90231b8d27d64fa89e11b762f6a4bbcdb712ee3fc46738dc79b8e102c80e89889b8f40744c74ce7879a0a340eb8db119ce102c80e8a4499cf339c80e8a4a99cf0f14673497789ea3fc44fa8dbb1f9e0a344bb840b12fd36ee1e2906513f536de7f8901d125a102c4924db3897609ba6d4c57b0625339e80e8a5493eb282420589f48ecb0f8c3b249afa03a26ba5aec47516b91b9622e86d10dc90b8e80c82e299b741441714bd199ce2f441078cda9b37362c8264379845e0de23abc96d101e100c4af413982723fc2368c08f017a030c3ab8e7101161b4209ccfa50271362e1fc82d09b133ba41c246d1801630443684d83805200ac2294d7ba1b635826bacf411d1a09aa6b9c883071a21c2486c8ad12a6026c4864901920241744834d719cee3e526b0c4c3018d356e2fd905e9a9f2f840064d0781c6063a507ca0f1fe11ace80a903e853f0a7c3594a0f941e406a347c38d078e) (q (ReplayFast.packedGroup 6 0x1dc68e813f1db6339203bc07719ca05346ef40df800601fa03bc893182a000c03b4005829e377a001c8d71bba000c1dd88f48007001427684ef13aa235c6ee80c1017a2e046eb80031916037c6be80e70b5e30546e782771bbe06740d181a51aa634741fd8dd903821edc29d85db18ba1f4418c8ddb0722042c1cc85788383053c3888ce505423e620cecc15006e373c041800513aa03246aa8a71132607047f540df9bae069c06f8c1501d20c5206fc19f0006322c4ea88d71bba032401b819d1bbd000e4ea88d71bba032406f80e301c230546e78d7d033e377c0ce800301b1067621581511df2155a002c9d511ae37740648ddf07ee30540f58c8b01c235f42158151000a155c6eb8541033e3f6a002c1eb191603846be83f7182a235c6ee80bd1702001401c803b19ca36540ce8dd9026a34741fc8bf4833b07ac64580e11afa038c1fb8c151bbe275406483fb04163474554819d168503660a88059033e036429341eb865602f406084171afa16bc6e783f7182a2754196902f048209241228d951b9a01540f584651bc10cb619580bd0182105c6be85af07ee30546ef88d71bba2e0465c814f19ca03f41fd83f91e5201442bc8dd886570e6446b8ddd0736376c1958b810659105e1fb8c15006e377c4ea88d71bba155c29e85490bea105a2c4c3fb1a390fde2c48dd917020c741bb83f71bc1162606f8c8b11ae37742c485f587320e6c2ae458991ae37741dd80e71afa377c4ea8ab90bee17d477885491ed2037c64580e7082e35f22bccdcf1b2a162478687348abb15e46ed44178192157420b809e8b1330544c985891b2927de0b88d5293ab235c6ee8ddf06ce23d24b8c20b1bc1105e20b8ce492d30dac47acde10416376220bc16d02e2105c6a948d796fe410a449c1511bbd1bce27b86688a4f160406a842b035d113e5ab852683b30a340ec844e813b0a340ec809c832f065c10e86f28fbf3324248907c814f029c13744198832216c46b811513ed1db64518915022a200a316c683059116ae21384ff0a61128e27c8d84849728e427d85bb094623d451c824b14f21db444944a39472128c2d584bb049629e40758b05163e2c5484888928b572c8c55f8e9f1472092c53c8acf12e1169e08a876d035225a2251c9d5147213ec1258a790ca63a7c81189708497092c5518a3909f640c42518111214e30cc58244a384962a8c51c829b11ea1afc08a88928577075c83a424b857637040b2824b05421f7c36c424b84662c943c7821d13aa25c451c828d03ae092c2d585a71d3e18b481584df094527e66f68e13042230f24becab113f2046c46c45d1919e046c53244a989ee25f2192c50318ae37f217fc41117fa1a1a004cc5100120c92171ccab19350b2e0ad823385da33fc11984ff0966149a119c4a905da130467f90c51d5e12540f480f304662de47ae423399fe12a486281e901e63abc260849504660bb47ae423385da1e3c15084c105c608cc73182b517422e3413e82ff0ba23bec73c8c25059643b45cd42ff97420b5c15a82fe895313048628eaf095213fc24a8d0f83d22de4683cd07205912a63c784a905da33fc2934d0786c236e47c5898699ff431426082ed0a3a0a841718d9a86c325bc6dc89d2805700ac1b0857e99df13d466b4ce785ea266627f899899af146474d901a996f0f6c0e6833519430d8c3194c49853207d4624902283170bb464284bb193215c40608287062609ac0c581b2993332142634c97822a06a47514c85804a20d263cc28d03ea427481144759a8611d48444c67851a2b425ddc1db20ea16ac74f861d2056137c1cf4ad183ae32647768d68947b395c67f41e5976a2eec1068bb683c707940f180328ddf2b4451e8a65080629ca085c4f11cee042c3774c6580be02241de8ef2984b09d41068e7888bf13c422f855097eb03f4794805080bb06dc02e820d03f12fce497909112c501160cc819501fe01125f1c055009e39121dbc08b01220eda336cb1514d607d44b243f787ee19b25eec8210446215a5ebc34318e22c744b68111145e076c6f9488990de22243a74bc586be18ca5aac837145e100c50e440996aa103c20489568b5316a40ae4b5d867203ca5aac8030802201a568ca3d108d2aae0808ff4934f053c5ee814919611d665f18c65134e1d640a68bd6934f31944d38bc4845708ac13647f38fe61faa4d0c01b19ad25de7a0897700fd241e483809b129522ee1e288ba888b343c3f141cf888a1a0c0e7803290bb268442e4aa79cee1e7254acc0711d604a46804a8189fa34ea53dc15d03fe12341af84ff1ad61a842714a5385ea019a528c05500652936812908893cb06f469f432188d2015419049b389f6246a4ccc4271e8d25f627c84fb142d25a6750817a92a3046c4af49059382046c45b47878f0e24140ec897c80130024555824919dd1cb639687f703b620424a6c8b7022a2082480c159144d0b3615282cc91bb148c18b468d867e1a32466cf71069d1e7680a8d108e5b0774693471f811e022c135461f8c3e319c244422d845a423238dc4e91a751b6e84c843c81530d4465a80a88db30bd40b186788d7b19ec02842eb8d6a0baa343cad10812103c50a467b8062325a33ac1bf207d163e0f480f287eb03cc0e8871e84cb1cb4343425787ea31bc7e681248397072c81f4139805e2372003c211000d) (ReplayFast.packedGroup 6 0x175c2a28003008635f40b680771916000401b8ce5000a327c008cebb1829000e6ec80431afa03646ed803719ca00140018ddd1cea30541b4803901ae0342001c0431afa03646ed8dd9000a39d460a8ddf00a20162000cd1d000200442b2856b0baa15242b980030026373400a8dd7007a354c0b28167003600bc17686c2807b09ec0d08300802b05b401e80151aa500f60b680431afa00dc672808d02fe1ab46458dcf007a033c04f40158006004c6e6803719ca03dc7bc8dd68023347401b8ce5000a42e46eb40019a3a00046ee83991bb2000c0088c8b002a30541bf83ce802b03640658dda802334740008ddd01b2376c6ec83bd008635f401b8ce5000a2e04072817f1aa6068400a8dcf1cd2305401c80d51bbe0dac03780110a750056072804f0e060c2a000c399006e339407b80d91bb6376418d805f008635f4044800500060e6c645804f202e15dc6a981a100b603746e7825504b6377c6e68d95000206e400a405b834237640218d7d01b2376c02d856718ca09c42bd405b834200dc6728005023d01660728c8a808703646ed803719ca377c02183bd1bb2016402d8c150072155c29d856307f603fa02dc0d91bb6010c1dc81c080b3377c001836512d230546f0910d0ec5010e6ef804312d2305402c810b024e322a02ccddf008625a405740439bae067c6ef80d91bb6022401b8ce50006010c60a803901a601ec02c40439bae000c066805b008601ee009887880b7017c6ec805b0b11010e6eb819f1bbe03646ed8089000a000c2ec858101b6322c02181af085601ec1bf8ddc81b7067c01b8ce5000a05d40d5405980b23b0c2ab40cd81b603346ee8c8b072a3782093c3650f9d042e01b8ce502ea01da06cc0d90b4a322a06cc03719ca03646a981731cce01da06cce67021601dc0b680d88217000c74580911ac1036668f868881a3431c0374077800a01dc06c80d1182a1994120810b00aa049c6e782451e263732093c0031ef9042e12080930006042c8068cac80ef377c6ee803719ca00f400280031bb60e6c03b8c15024e0d9403f4127800a00dc672803d1bba377c6ed839b00ee305400186a320f2376203bc36d00ed042e60a8d95000a373c4c981d481b30d94001807f182a377c1b680d881ff061468e40d99cce3772065cddf000a0142057ce69182901e61b58dde80ef1edc0658f82806f01e401b837d1bc100de03b8053015e34746ee807901b2376401b8381026a305201bcddf01b201e46ee8037085636246be40379bba01e403b812f1a3a00dc1dd8126815f03f40954037806e014c03b80d91bb202bc0d08d5302fa317a06cc10b00f102be6ef8ddd00f20d940028001002214ec0578af3182902be774803780f200dc1c08de08023176c2b1835900223bda01bcddd1afa014c6ef807906ca305401b80af01fe322a057c0db000a000c05783990752376c04483b9079617dc29f8daf1b2a3b846e780d91bad00de60a8ddd1afa377c03c8365000a05b401b8c8b0306354c0cd81ad0b06159c0c3815e806f036c00280370f6e14f42a4809f1ff20e642ae418782da30546ef8ddd000a060c6a9819b035a16141fd878d1bb104be07e898c824f3764085c3751bc103fe03b800518be27dc3f7407980ee39bc6038dde80ef001403b8ddd1bbe07ac093885f00f2376418e83f100ee37740d28c151bbe07ac0858d1d024e00140018b81085635f41b180ff1aa609a42b485410f6e322c0c381b281ff014c046817d01fe19fc09741a583d6000c785412780060db47858c14821701e41fd8dd880f307ac6ef80771bba00140018367062a0b342158d7d00f206947688c1519161a540d9803702da049c085431587b63ada09ac0050f1a04d42b48d7d04d21e646a942cd9bbe01dc6ee836703d6001442f41eb9bc20d946ef80771bba0f940028003066e0dd46ec8e6d065e30543c68607082610ac6be8397191601441c88dda82bf09a468e407780ee000c1e9407780061eea028c36b00430c6c1de86a70f6d001603b8d7d000a37747a4800300ee35f40028ddd00a2322c0f58c151bbe053c67280211b9e06cc0b6817d1aa6375c0af86c71b99008603b8d7d03d6305465c8ddf029e339407e80511916032c0028ddd000606cc0b6817d1bae354c2ef8c4f1b9a0cdc0108ff51b2907ae00281c19bba062606f83831bc1014603b8d7d1e820622002c0511e8200120c4cc150312339465c81a580963c62002cc1500a201dc6be8b81034a001467241a5872e3b041d983b51d050146068805119723052068c0032199014603b8d7d01a2014409e80270d5903466f080d119ca000c7368189800a3052068c2cd1916000c0298de11cda062408580911bb63d9c60a80d1077e3fe42a58ef1041637641b487d08313305401b8053077e0c7c18e8ddb1bb20da48618e888217014c31640519916000c8668c15006e042c0b68ddf06da049c0288de0824f0c7c18e8ddb0d463762028c0771afa042c00190cd182a377c0a78ce519723b440c4805301fa0db40b68c8b006e034409383751bb21a8c6ed80910d060a040488dd900a62e0402880630af20e641c9412780a605b46458c15006e2e040938cb5069e0fc41cc809f0a9614fc3d88993033b40dc35e41279b9e322c23284631b2a264c13781268217000c8668c151bbe32e40a7906f19c901de0018893182a))) (q (q (ReplayFast.packedGroup 6 0x25fc48c828d087a132c32186232072423c0378a291fb212e424589fb14120f341e28ba90e1507560e9809f145e25fc48c843d031202742f98a2883a72464515809f145e10f44bf8eaf13c221bc31286452111073e1b2806b1c5e307a04fc1ad013e1bd4514409f898225fc21e81cf02b6027a0e7d0b112fe13fc0bb843d013f062427a8223013d0706398844109fe142428889cf038202cc0f18331050a27ea0e0c339143506e61fa8a2e835f13040d6cfa5145506ae4378a2a834b130412941a19c920b820cdc28d03ae28dc81541979fb22b220c4c18903062a7a0c4c9ef09f606240cb833701e6074466b41999d4e406a0cbc06f13de1bf4428418983062a7c0cb85110306025c54f418383123abc0c14197832e2a7c7578197153e06240c1c9ef10a2060c49d419794fe10444284191884614c20c4ca9b13de36b449d41838f223f6453f806b030601bc08c84071c61060e7ec83db1c5e0d0c5458a4112763f6453f85010be62a741e681f5078a346c60d4133831204cc0c141898d9a04ce19b81891cde0bd4212850101d6019c26081331182006482a833d022212fc1ed835f04ba39cc1c280f3208e1e8c3a3418983060c340d882f501d6130438e833d0f3612fa0c1ccc1084a14041ed8fc11dfa2f1402981210dbe1bda004c9030012200a0bfcdad12c905d6179802282bf22440ed880e82bb0d0c059410587b6300a068c10502fe20c41a180d0826b04140bf8831073213d40ae815f17dd0346082839902ba289408281350672034481e8bef106d04d681e810519ce1fa409a8175104a20b40ac81670d161fe45268811021a1fe441982d31046271c0fa8d5682eb13fc0c58811149a1fe209ac833026a20da082c18302ea20dc2898175106e13fc414848b0ff220cc0c8819903e607d441182a1032e0b4421b84430e7e04140c48164833312442458827078a20cc3fc84ff1d5e062c41188110a0e0a3426786450c961664312861b043211cc1b5824f105d06460ba8837105211940cc88250922209c245882f079a20b482e8eab0c86192c41586370c36064412787dd0a5a15b433b8caa8333122c41987f903ea3abc4114191906610f4263857108f20a1c40884bb0321065e79382a11b150626150843d02b61dfc2f4882d02ae10744144187887218820c2c29d1fba33320c1c83102ff13dc0bf8d0b106505fe855817d898210f20bac829105e0f1c27a904082bf0d0c132415d867220a209ac5031f7504be47b88ef071a2382093cd731129047e02a8468823b17444f4410b8e7a0be43b840ff9d7a3c4c5af40f992ea243c47d81dd125d0166396805881ef341c6df40f186661dba06fc35f08b22a0a06ec8eb126d036e08b811513b9036630685c905bd0346413882f01a217cc41840d18f9a20aa065c403057102be0e8807b884e0bdc0558197018901e6014808f003202440f784b7096101be03c806e80e70b4c086406f92ae297450a829900f62be40378d9715ed01be50a806f137212ec52e895700f6344c03982f310e63f64559806b015e1f7c10380cb019b0bf44bb40af92ae2974439806f137202bc57d807b15f216ac4718115111102be0398fd912ae297403d8d131a9221cc559806b015e38bc065cad515660f341e28c1a815f01cc4ab8a5d00f6344c6a48873156601ac112834711c604a403e8115179101ee039807b0be62bda03dc9571b5a285203cc07305a61e7c037810d137101ce57e807915fa13d403789b900e62bec03d8a9105de3f8410e809fa036135c81a407b80e62bec57e84f500de26e450a901b0caa0be426b863503a240d4250821d05e62bc4323838d051631f456a407395fa1304039407785f602ca039cfa515f101be0398077046601bc5484079a03a297203bcafb00ee2bf427a85190b82406c26b84db142a0ab481a82430c8d01de757807394ba255c50a806d89f601b2037ca1505f2075c4ab405b86da39ac6d84059903a20c40eb880880a3178c36d404d97ce351c1088d4a80871e54157403d8ae20fba01bc67504d500562898339016622d400a897312a60cf44af84f918d61b044b64015807a05744da834109fe11042898339016600dc1448331008613bc2bf81ff002a148c290833d000a013402880f114b1014652c8fcb0a1e0a0416a819911d633646788213179d01361e98a5880871b9c2a6403d916a001401e90fd182100f645a8570802b144c19c80b3116a001466482f31b4e12ec220824b040a005401e857104cd00f6049821d04aa30444b9895320c218f42f88c6b0741005625d82f31b4e110445a802104da09fc26340058a26001419c80b3002a00de047808b006e12ec3a940378116023c813800b0e25005600a837f000a22d428990cd01820b5453d84c6802b00540028341219a03a407388dd08d2337422381cf040d00861798db2802b001445a815d219a004606084c6800b00140238e71017a03045e0815d06720cc427181bf16be131a002c4ff06ee11843b24003804e00b4350400192e200040c48dd9182a01e401b8ce500720004001816d01b2376c6ec831b00be010c6be8089000a2e0401087d10902322c2eb855f02fe15146a98073193e03e406a852b023a373c0e9830b1b2a0134381400180020d9406f83688003000c0218d7d02da01dc6458ddd0002005406b8010802b03646ed8dd90fa2) (ReplayFast.packedGroup 6 0x4542b68bd3038a1d8c319429d987a1c1468042878562138468a42819dfe062213cc1db1259099615a808d011e022c6b78e07195238dc132878b1a09099671582651a720b0c0478e07058a09e40468c91011632a40138029056a0a047fa870708c23ea2140cdf11b9631042d08fe684cb022c654808f1c0e02346b78027056a19cc07d85650b1615cc1328d051c6e32447bc827b1fce05b47a58dca84cb0ad40468d6f011632a40478173192215d20ccc18900e6144c039819910a61244015826510960d0c42683ff1d62213a0f7c76503de00ca132c0730332214c2488e2f00e60664429849107320f3401581130916215473782d3107214b40fa82618cee0b8a0ccc0730332044c247885509ee09946c8419989ee1a04015407390ae0344039885304c21bc2039c85701a201cc14080b303a20662140c65b0a220d0c19c884d080a00aa039c6ff10ad00ae06880650056219c03981d119dd01ce015886702ba216c531885e805700ac757883a80570344015886500ca17cc431811318f22054642884905f60344015886500ca044c2f9886318f2205422a82f3096613ec34a807304de08ac12dc293018d01ce04983b310b221a4362402b80e620ec089802b102a422432185b920460342039ceaf04b500ae12d869500e620ec032825b09fa1a5414088490056062a140c06509760344089825b1e3a0be431781d110de3efc431402b891600aa132c1db01a1096e12d80d084c3076c089425b84b6219c0328cef03a2339c059425b90ce034412ac06519de28040e8815d0831094e206840700dd045e3b68117023222620a0cc3d1a6a0504680411382260984407411384a6202412a880101a2314c40585390322044c1aa42558d0a096c3f28261101e09943fb82f300e624fc3fd825510050996068825310120774130880f04ca1ff427e824104b605dc3fd8de904e31704134c4f70a310996068825315b62022130c2530dea202212dc25b04a6202411286f5101d0976261867884b7094c40490ab101909564d280d084a7094c12a8803100e3f640c884f90d0109561298fd9068621a467e80d084a7094c12a8ccb067a064212ac80f04a6034447e815c84a7203c204825301660744407871501a1094e4078803100e03446cc8ce70fc9093e516874e8007006c001422b896e08aa122c44d0c05088e31c816684370c1c66d41ef896e0de20f5c4ef1b1507561f08c9482ab10340aa41cf86ca18c20e0c23304a506e608a8fc68057110427f84bb1992047c371857f054200aa057c29b11661afc33482f902221db42e380ae835f0bc44cc806483230644757817c8323064449241ad87b2098468441918ffe244414c81910d7e42940888c33127906ae3a0881f00fd064644f817d12223abc49286670ffd05f60be894703220744059806483232444677894682fb24444a38065128205f4673889e82fb36641a1893c81b300ec6308c24817f15440b2409f813e05f4515409f81b2027c7de8a28813f027c3988191145e01cc0c88a2f1fb2064451780bf087a027c2358d49123227840fa80d101b217fc17981ab044a428450f88bd00de28941f441ab81a224644fd806b14120f346dd8ded183628941a4807c8323036432f8dfc81b303640c8417d817e05f20c8ca2f017e06bc21e40d9817e10f404f82f3032242840378225117a287c22a873100e627840d58a290be6321419c8919145635240c4816713f607d40ac8c4d1ab203642fe8465096e19dc1d58ad3195630e20d5c0bf087a189c66684c114550646504819114523f6408989fa83232824313811313f6115c21c8a5a822714dc34c40bf813e1cc40c881ab022628a404f82f30a1206e425e80d105fe144405f865e822706440d68113145e13d404f866b038106b604f81910e6206b40d5c073145d06460c890b1145d06460e7806f09f2064451489e1143e24641ec8513091606ac515862f087e141c14f86370c9e0624830829703a7087458541cf813e064451484bb05e6073c5868a08839f06445148a1f1fb227ec1e290850bda189428981ab832228a44f0848b035624620c8c6f5145e10ec0e78191141236ec22b86290be228248428a1e832313f404f8a1f032201bc51282dc839f1bd451789e10a7224640c28a2a813f07bc4f081d51456074c0e7844309d6027c51784fd1232346c62281e903ea36740f5849683df07540e981cf08a213b404f8a2f1a7e38b20e7c919039e27ec0f5c09f145e39bc0ea8a2b013e28bc4bf82d313c207647ec8a28839f25fc14681d51456074c04f8a2f06ca073c0f58c45116a19dc0f782d313c214b40688e2f03ea01ac6098c1d07aa32aa0f7c1d3039e07ac62288b503aa027c51784fd03de14b469f82a3148907be00081d5013e28bc51581f51d5e27820e7c1d51456027c51781e913ca073c00081f513c2119428b41cf83aa07a4515809f145e0b4c4f080d103ea11940e741eb92fe0a3404f8a2f043636d40f781eb0a59086e111836507aa1d0410d422386ca0754515809f145e0b4c4f08be101a21d040fa806b17fd086e1b281d50cee32cc60241ef92fe0a340ea8a2b013e28bc6c981f513c207ae1698daa83ab027c51781eb091e27ec2f9891912fe0a340ea41eb813e144c51741d581a22464035891912fe28a4622821b0b2e188c35c41d383aa0bb40e9809f145e)) (q (ReplayFast.packedGroup 6 0x33601581510292331c658830d027a0b4c2328bb281970abc09440a98eee11744664025804a3abc73782f505721e0c0588eaf05ea270c29c8513091602a4638847b055d029e0a4814f195d027609e8107194901461668c54804b00940658eaf0a26125c65b8051013a03340658eaf0a26125c65b8051079a027417a810f030e2adc56c8a61078e01ac2068299187a066c05389bc830f100c08c8187155a01ac1e4829c830f100c1e3905f053a17ec03586bb1581043e431887710da3aac44040cd892e2b9c0cb83cd110e01bc1e2806b0232094c14e40cb813a3f646d68b191fb23abc2898301013a01446d68aff15d6223420182bf1621014604e80510a26339c24b4051844a144c7578fd90602014453a888d214a2bfa028c1db00a1027617a8eaf09fa032c0668fd91462043c1128615087a27c404e8d3b1305043e0658eaf0a260bd4066830114323f6451880d1141a043c201809e821f3f1430b8643013e0f1c21a84d1034e161a066c0d10a2627fc24b806b196e28642038999141a0f141b885e70bf630e451140cb8a26122c29c80d105ea032c032806b0162109c4d8810f019a30f41e4809e821f0344206809e819b39bc17a842713620344032806b09fa34ec64781e913020ec4607828d177e309c123810f04fe308a058c513091614e405840cb8a26122c29c80d105ea019404f806b081a0f243e680cb019a109c4d88c8f05ee30f2066c3111409032e289848b0a720e64058c3110695029e4d88521019900960c3846b1d5e144c24b8cb7004a029c67380b11a823282058c46b0196311c7578711031e003407180b081973abc2358513092e32dc0658e8f0279032e0d88eaf09fa1ef41fe84f106c635ec0ad90dc814f032c0c3802503a63abc2358e6f0a26125c65b82f509d60f8c4cc80a703c60974186815b03560a1c14f8261051a0b72143c46b09fa2aac0959095003a081c11e8c6304c109762358513092e0bd44cc84ef09d613f41a68eaf08d6353c0f180a70a26125c17a899907c632dc6218f410eb209820f1c3e303173abc09e40a788d6144c24b82f5133213bc2758eaf196e13f46a480a7031a062c7c7418d836235ea0c5c56d1bee0c2c13040a789fa0d32012ce6f05ea00941868f8d04ba0094148846b098d00962358513092e16ac7578cb70fbe0bd427e879b014e062c221802509e243741558363020e1162053c4bb07c20f8c0f180a70065062e2358513092e23fc2d58eaf196e1f7c27e818b207e063483b426180560f3413081f5107e20f44208eab10850986015846b04c1074e757846b0a26125c65b82f503a60a1c40981f510360f243028999079a37b414fd07d040d0a1e0e98eaf08d6144c24b8cb700d60a1c5338eaf0a26125c65b82f5133226b41e283cd035630f2143c06b0a26125c17a8407023226641e688bb0539074e757846b0a26125c65b802b133e26240fa81d30b6e16fc158860109ba268c2018ed683a700ac08c8eaf092e3c044cb81af133a0f340ad89a3078e35242018dec830f032c2898491030e3abc18081d3053e0a1c4dd899103ea0c642db85bf0c020ca426e82b086533b5c20189ca86333abc248830103a6264469489ba857f356c70842b18532141c2e186130a5e0afc23883d702623ada143c43903b60e7c6cf862b1316170408c8286853f204c6cf881c83a73abc0eb8c79053e40ac6b482b309be0a5c15888450332074c5dd42b19d5e04646868a5e853f31e42de85bf0c4e18045f2884518f2297c5348e1114d9061e0c381d98ada144a0c3ceaf0a260c0424880cb030e367c5408eaf1cde0bd415c81f50532141c27d81d915ae2b7c1ec825d15da10fc32641d99d5e39bc17a82b903b211ac158829f138e097458484c70d6a100c1e388db13f10ae682d8152853f07640fa829f056309740378b01087e188214fc46b1d5e0f645d7825d138e131c58d88db080635320ecc6a510ea21ac43f867907b2130c5d7888e830f3abc6d68a5f108a04645408a6d14ae100c5348cf920bd02c63888ed1027a02c40c74147805a006c74e86e2820303f44c28100819711ac17f851301a20bd475784fd013e0c6424b83010196100c4ee8a1703b2299c69d81471409032e757851308d60bd417f8319092e0c04065851308d613f469d822503d200442b68c54802300447be40cb88d63abc17a82ff063212a406589db140a282c50383d9087207644bc81f50a0e1c84326829f052e1b644f640cb9d5e027c17a846b05fe0c640658a210572284a065ceaf013e417c2fd82f508d60bfc18c80cb13ba061c50b40cb813e0f1c0688eaf01961aec4f18737022207d41588ded1b02236c2874319813e11ac7ec8999196e0f3451290651bda07d44ed89df13ba3aac4ec431586ea1862185c7110eb1051e0fa8507078e188482e84df0c8a192c2e2861b057e051c218430187b604140e642ff9d5e271a17ec5511fe90bde1d683cc84a30a3412842f190e22844571891f15190b8e27b89b285c33c040c442df81261b1216ec2dd0e66309a16ecc730c1d0b3616989a7059a050c5ec42d398ee338c109821119a508360268beb041a2fa2166c9a70e650ac60d38ced027e052c6908c1d0e220ca2157c3db0c650ab66bc8bf1029e331213cc2ad14da09e473e42ad8a263f645258a551086122c1e6892d078a01ac65b83db1196) (ReplayFast.packedGroup 6 0x82c51e4025832231c4489809f0786103403f81408043044c0108025022d008607281911132144c0898eaf004202b40268915080e3d243b4404d87b6186403483fc80430efc0c883571cd6122c48d8021122a009663883cc8043101c5e685e706dd004601280110a26123c0268e2f004101465e38cdf013a029a010ceaf0a26122c24784fd0042154423d818f0c3100860288eaf0a26122c247802109d613b423b861901522682010c09f00a2034475785130916123c27e802100ca01ac2068765079230f409e8f2b0eb10086737805101a2144c23f83fb0041014675785130916123c09482af0cba11fc032809f01a201ac2068c5507aa0f2461e404d8022144c24780251b5a38bc028804d0a260f6c23d83fc809b0134289848b091e01947578129019a01ac5ea84070dd2297a066c51309163abc43a88450fe220641ec887e80a33abc28980510916123c02dc9a102790146289848b091e41cc2118eaf1f9a04f2026c5130916123c75781110f1231c41ed8fcd08f6186201bc34b06a2013c62c402f88ee4082010c759061a0142008c011004a3abc2898021005e041419b83db1fb2144c1b28e6f1d5e13f41ba8381067e346c0568619004e154402d830d21ae0e2c01b86b50e1d00de5e38cdf198a32f46419002805f144c2b68eaf01ae1c4401b804d004a04a401080111fb213f47d6810f03d20b4c5e8813d005a006c01780f507c6041c70684f101b6114c066849f037604c41138f65071504c65e1820f1979043e7378eaf006e01340a982f302031ad418940db997e338406d82d90331036e5e48ced02a2331a06bc037009a0094094802103b21d640cc81290eb2034414d86bf01a103365e5820f19a900de012804d00220084737830d02523f64757803703d239d4649820905a500de066851301ae15b47578e6f061a04a401b89c705a500de75789e71fb242dc4638e6f06120c3425e803681af39bc184830d1fb213f40ba84b7036610a4070833b0e9209ba066c3750a25016e0168551040e0b4a026c02500223abc176851309fa0134111805b0df502b6388868880b713bc1548314809b0bcc41a80419cf6131a010c0111fb200947578021095e01340c28788804339bc75780110a260dd41be8381004a3f64010811106ca13f41f283db066e3f0419f861907fa148429283a701ea1c4468d805b015a01040a7821301a213ec0ed8885200e21aa020c041061a1cbc106826f03ca05cc38740418082435c181820d029a05bc06881db0fe10106020811107162b0c066810100be1f4418d80db0bba035c60d410197f2040460b40db80be1f4418d86a30bba2edc06bc1b70a55033660c810117f502b60208c55061a435c1e880ad041e2efc61b8c3b0d4630f2056cded1bce37ac3518c8c80b70094737805b18aa303c6a8830d0aa635e202dc1110a12016c6048c0d18162f9c3e885dd0bc215243038acb082a2ed40a6872f0559016e0a78039082a181c2a08c9f0aae032406b81b31aed00860e88bb10aa200841ed831480430444257804d0f1207d46cf8fdf01a218ac2ce813d042a085c145814f0c1d004601285130022074c010404da1a6036c464811911710086010804d05e6016c071825f174e323a03fc13d00d3041c054405b809a0bcc18985130042013417980e10356125a026c0211e820bfc0888eaf00b6315403f84af0fce013402880d118f24342026c069009a0c0a03fcc7107110136257804d0fcd01a60878e5e809b1c44098814d01a2075c026816f0fd6141c624405b81c6098a010c1111cde3abc010828b061a1d0402d8069015a1d6425787e701a2062c10e807f033235a42de859b1afe31e40a187f280ff39bc183906280d33abc28980cd092e144c75784fd027a0f8c22e84f080b70084737829105263abc18382b9018d0086289805b0042125a02dc2ff02223abc02d821d00d202b40c5805100fe01f484f80c1003a1d7c11b418b8fce03440eb837b0b7a408c8684143823620fa080c14d0fe501a6757813d09fa3abc02d806905da1c4408382e480d3033409e802d07c608f427884431765016e17f85131d5e016c38882e7019a040409e8111003601f462a80a90fce10645dc8069029e0342054c3e3005e006c05441018e22066409e801b00fa31540a7820d177222c40f240cd820e04f202dc0ad0fce321c27984190286034403481d70332033427783fd06c6007c03e8bb9051a016a066c4fd05da0ba40ea89851c9213c2034c1d7190e0a6c146819b190201a402d8da2815b0f6c62340119d5e271c28980251d5e13f40668677002202b430c83fd020e065a056c51309fa063a008c0111d5e39bc0658e2f05a60c1c18680ad0c320f5c277818b0eb2392406887f305ca06643d4810083572e9c0ef40ad81c6022c00d80ad0522031a008c513092e3abc73780cb1c5e07140d5830d060e13f400884bb052209b40f1802d08b2041c3b287110886447a008ceaf1cde032c71781c503560c3427e81e30eca110c00841e38c3204f4724875907161fca0e9c465092d071675780cb1c5e0b4c0d5c51308ca1c020cbc45f0c31063e27783db08ca3dd20c3c1c506c5043e00d813c820322040fa8840819b009427e810f1cd60c74066810120d903367378e2f0a263abc5e48ced19d60db4066410f9cde38bc2898eaf01962f246768ce906d6)))) (q (q (ReplayFast.packedGroup 6 0x3f04031c3db098e3bf40998e888093012403c8349068a12dc1798055067e013c10580f304de144c617828b1a8a3f3a024c07900aa01e40278079068a018c06680f3016212dc179822b04de006415083db067e012405c83fd0586139c61540cd896e3e4a058c3db1aba145203cc06305460a9417984b700f22d14019832f06661f7475780f31a8a30bc82040af85e2238203cc06309da02bc86d8078815f018c15182a50dca07b2031c7070886114465183db096e0bcc2808b4500c602b4058406399e604e475780af19e61c1c25b82f307b614045a28063068a110c22884b7040a126406584ad0e71032e0798741185e0f346e48c3f1bde340c714820f061a044c0a58d8c815f02bc3838443096e0bcc1ed8501033a2d14029806281732b140158a03150e2b3464b88de81630cfc03140af8e0e110c2288cf3096e0bcc09d82d121060812056c13b08b20a940168f5705a102a64cd88b7130e241475189c8814f0ce47ec8005184202f4048808f011a0ad41e980a9014e1d1c3ea87c10ef61e5c14d8355071a0f1c35f85ef1c0a35b47db878b1c65029e00180a68153436c21e877500ee1f8a053c0b303a2406c281810a813b0244047808d056e1d84712409591d63742035c8af081211d4343405b845a056a00ac34106621a0c27f835f091a1104122857e800b0d041988683000a0cc419c84ff002a123422e846300b613c2034cc07000a01a422e801480d3301c002834106621a0c603833909fe13c41988003002a118c02dc39103d60a2416d84c6800b0d04198868309fe119c2328461064213c40de81ea800713fc1af848d0672000c122800509c6296405e83d2806f00dc57a4051980e0d7c02884c50df6016c33c80ac80cf301c1af82a100ce3d8477e8459040207fc88a822104721b6472440678542131437d805b0cf2347a02dcc0706be07040ad80ad0e55014627780948087010c6038b551106131426088950eae014416a805b00e606945f686791a3e392477e405b90f6010c4df8c67215219e4457405190f6220c1ec84f90e4e01cc021806705ea142c854404d8b8231d428c404585aa019a021c6b10f5e100c3ea40379106100c587402f8dea27f2012cc4500b206a4387402185f20662008c1291e823ba402240098022044c7578513004201a4012802f18e2045c0048491032200dc45189290e9e16fc30d806f04a60f2453740378a260024248819102260094757802f18e2045c2038043080e01341278036809b24ac4b0874f079216fc30d8a6e8087226c12788a4806f24ac1ec892d080607f2004c113004a3abc289802f18e2045c0048037008601344ad892912b21d3c16785bc809b044c026892b053226dc2018960809b1c441ec84b5103224bc4918df507ce0b9c47d82311265010e27d889b114622a445582990a0e10e40d688a4806f002473785130ada044c0128eaf005e31c408b8759034e0c2402180ad07fa00dc27788a3114a0b9425a889c80870dd424b4037815a0ff41eb84ef05ca010c2df857d0c020fac4aa8eb31271002673785130ada044c0128eaf005e31c408b84fd0a72270c4d08ed506a20074027804d015a18641eb84eb09de014402d8759061a0c2401b82e50e1e03e418288190011016e75780250a2600bc638853900b5013675785130a72270c3b1402f89fa04a40658337068a00bc05740258a26044c757806b009a10340c8802500d6044c026840d0322033429c8eaf013a035c289806b019a0134089840d032214e4089840d0322027427d838106fa2f4c0a88ea8813b044c08a88a9114222ac1e380b8809b01ac28981131d5e13f4053853903220f341e480a90ada02c4026814108ee0272058c3cd01520f6c08887a319e9029e0358eaf0162029a06bc3c70dd2249a058c113078e22843338926814f03342898eaf014e02c41a540a79d5e144c03580cd06fa13ec08980a701ae04442b086e91135035e6808115017222a2066c06b0a26044c7578491091606441e6840d079202a4058c0af0cee0132057c187019502a60898129022e3402053c8ab0cce24c2035c0a70a2612440c8806b02263abc03788a704f2334408a874f053216f42db85ef0b8e25844a586ed07460e748428093120e0e1c4b582eb1ee6062410e8942814f01ac0898eaf00de229c13c8967022a09c43a7406b8226046425140698042004403480a7022601ac757806f0a260c04188848b196d029e0348021002213f41128ce7014e02a4638811112ce18544b58591030502a61128eaf09fa24a44ac895d05322b8469d8902814f044c035ceaf214a24b2034c0210a2600440898eaf09fa01a4248830100d6089430a87950e4a25644ae8939213602bc481406b9d5e144c180811300d6100c4a4807f878e33f2035c51309223abc1808539022601ac1e3894900fe253a035c7e100d501fe08c8a3317e501ae2898eaf060213ec824894880d3008427d80110d020642010c01100d23abc28980211226027c03580b1122e417c03f8191092e3aac65b891480ff1244180891b1f8a2452035c113081a100c0c88301122901a6008802119ce0084112891b087a13f43708d3b11f1008601085130922246c29c8c53123900961ba80ca8043226428981131d5e064401080cb030e122c1718c4b013d00860c881d90a26044c7578021004a245408b840717aa) (q (ReplayFast.packedGroup 6 0x2140e882f310f612ec136809300e616ac4388fb70bde3f5a039c87b01a21fd447586b702f234c414b81571d0a01ca042c0d105f201cc3c7894480432084068808501a2008405180d109f6056c04a40b985161d7a051c88b0172224406087f501a2028c0cc829b09f60fcc43883390686301c4db887a818302e444880c119ce21c2060c88b00fe0342051c0b9112203441198847190a028a05cc4c101a2030442382990171030606884c10466092c0cc829b1b2e203a05cc24b1b2e044a051c8210982092c63c880e81131304125408785d6028c6b0408583ae203a041ca11118a026c4c340819926143a034c0830172143404180850112021c26c850309a601a439484c1018a10f2034c0830a06134c28284d9010a022404380690ea21084260908b0eb501a603480830a06134c05c85110182032c04185090102069402480668197030404184d9010a022404387670ee6031684584208183020c28184c109a501a604280870d9e172c2e68611018231ec0e8808301721444034826909b2021404484210f6501a6041815d01061424040806881831b3c2e586110106141426c80850112107c3a840b98cb21cec041c0090d5e02e400487bf0e8a030404187ac8183046420187d6810702e400487bf049a1d14041850101d6009c36485a7192e1d740bb8778817300243e9409d813a3dac04b8511081e04d204ecf6b013d0266649875e808b0b8404f4027804e0bcc28084b71d06017400480490089017600c805c80c7009c25b80eb1069009e004801b8036012403182f3127e03cc0e8809d0032009c05e8125036616cc17c905b0131027602480c080c7006c1798c5b127e008c37a8d5f0a22197c29b80650efa1322027c2f3127e03ca025cd2b185a0524713401b8036109401180490a02263c29883cd185e1274019c2d51c51006e01182f3127e0f3402482f3127e008c02783930066006c75c805305aa30bc6b18e2319ee04bc0258126809f01244a2403380920b54179893f00460f6c28087270d66059c1c980330aaa06cc070804f20ee12ec12b4033985e0f3418b90d71ac6388c019809d1939013e179855510b9012e08a890113e500ce1e68c2f1b0d008e02482f307b6140419e833f00462a0c4f580df005a009c2908711020e112437d86b50d661ce2011c0cb018a0024024833f065e0cf419b82f307b614040118521154e00cc0258d610526013a025c0630dea002419b8023018a032c1258439067e0cbc19e82f30a0200b40a3804b03a23432011c0c5067e0cf417985011f82008c05c40cb818a0cfc19e82f30052009c06b40c580c6002437a824b08720cdc1798501084a008c06287d50f2e1f0434787e2818b012400480c185aa0432027c4b705aa013c32040b98f6a049203cc5e504dd018e004833d00920f6c3c28a35112229dc14c86bf022204540e688f280bb00a486d80b0809f12dc0f681c3045e290a025c5211a221484722823f01822e9a024c04900aa0f6c28080db1ede0126025833701b601e402482f307b61404027870700ba3f0419781cd0a4202e202ec049009e036c03c87071b06012c2ad868d03920b442808049009601e41ed804f01b61c1c6c1855b0d1a40543c78425001205ac355849507f60cdc1e9860a809f012c1ed8efd027601e42808fe50e96013c02e868d20d9017602580490032030c031404f85e63f04290833f168a00ca025c0c500f20f6c2809117018a039423580db001201e40258d4507b61404225804f068a0bcc25e8b4510c219c2027c0f3069e013c1e68c2f019637bc6e48e1500ba329a062c0c507b6012c7b840c581b601e402485011a4a1c1a025c0c5009612f406d83db00f214047f28f54818b031402584bd01b600242498065079a1c1431d40c58a0201e406d804b097a0c9c7aa404b81b601e402482f307b6140406280f5003a007c0258e451eb2114c082848505a103d606280f4820b03143d240f585e62d1403c83db07fa0c741b183db0a0202b437b40c585e62d1406d807907b6140409d80531e520d3c0199015018a0332072c0db0012127206dc0db09760bcc5a280e502761b92072c0790e0e0cf43de40db80f2118438340cd815a049205cc4531ae200743ce409d82e204ba03cc079054a0a8c04e86970172022c01986e506660c7419787cf1d5e19ec07983cd093a033461782c3058230fc71f8e351c76363469b8def01a602241de81450e9903361e6849d1862019205cc3db013a0a8c15280db00660c741fe82c3058e012415080b9065e0f3406680e50cf601f44c98c2b032103961ed809d05460a9406d8033063a0ff416182c700920a8405c832f079a033433d87411856064428a849d11cd036e06682a3054a027403c82f31f1a035e09280b11f81033603c82a505460a8402482f309761b9419e8e4508ca09947578cc10f021f0435887d50ef61d1c64b86ca81730bcc21184bd01e20d0c81b8e44813b0a8c1508049013901e615182a1009201e404ec2f318de14845f1407980f2043404e82a3054a01e401982f3127e0a84186867b01721484066868d0645033617983db0a02324c3978cba81730a8c150804905e60f6c2808f930e72324c885409d80f20a94372407985e601e425d8c5b0aaa1c7a03cc2f3127e3abc15182a1009202c403c849d0f360c3404e40b18a4207b45a240798186) (ReplayFast.packedGroup 6 0x7c01280290d6a0032012c04f0a120b5400f81b1096e0bd41878291004a2d14063402f804e00ba014c2f5011a00a400c808b01620652027c01f05ea013c02b805b0052006405882bc80b7015c00f805b0362004c02786ad0cfa03cc33d90b680b7015c018c01f05ea3e34018867880af013c00186610c3619642dc801f05ea163c165805700b60034018842705ea3df42a780a500d73c2475c405b8a12069c035842e809f000c330861b0cb216e400f80eb009e009c2c782cb1caa015c02d81a7066e0194205843280b70bd47c6800d0dd6038c36a404f803e0bd4529830f017a030c81b804f0529007e044801e80af3114140809e803f1bd400f8ff100ae028c1c740578dea008c1c74025a06e1ab200fc01f1e92007c02d8fef00ca427c523401f80b6007c1798031098e007c01280f300ae40dc35a4057803e0bcc1894025803e12dc01282f302020bcc014801901620eda018c2830625009600f82f307aa0c4a00fc05b003e1bd43c2401f80b63fbc03b8031003e015c2928081004a1fb467d402583d2363c0128dca80af0204189401f9fde163c02b801f00ca0ccc03e86dc80af38bc0328fef00b60d8c31d40318b1e0a0c1ea807700b63fbc032805700620d8c04e405787aa01dc02d8fef00ca024c02b801f06c60a0c04ed0ed0c75024e39382330542086a02bc28300ee016c26380ad00ad01de7f7806500ee102c132405b80ca016c37a809c80b73fbc03284c100b6024c0b380af0f720b440e58285015102be7f7809300ca016c26084c5015d024e0d28093117d02be032828502ce187c054c2b51c6e34e46b78c911c0e03ec0c4819904f61b5c78b405b8006198430d84c1056a131468f83fb1b82187c1428e371ade324470382651c7a068c7a6818904f61c7402f85d3085a03241e0805a813b3fc420582a6812f27a40fa89208113025c001402b8d7e138432b400381120124288850d0a0600ac68b800315922734053809d1631000e04480490006144428685031a2e0f6c054807500ca0cdc07940a987b614043a588d0800714342818511011200ac02487cb00ee000c3c0402b81120124288840b081e00ac05380a3866e163a044c51119f6029c01740778e1a02743e240758a020602026cc75048219542d6804d00ea010e176872b02b639ec0b28e95008501d650e824117be0aec4af404d809a287403a8a931ad2257a03aca1d04662994036895e80d322dc46288d511ee2b44456406180d2355202dc069017500f60eb8250806f01dc01b80a905e600f402d80750112074403081db12c203cc49f88050d222552030cb0900c221fa044ceff0b82198c28681f70a22103c378887e80eb1bd454b405b807a02a402d818900ea36640138a8e80eb234c62d85ab151e2a2420080a30a21016e054805b05f62d7202dc0a905e62af402d81d101e624fc6738ab112fa30d202dc2f9015100f62d180a9001200f40328abd04aa06bc0578c5b07de1aa4558828b080234ba01ec03d0b46021c1798e7b098e016c1798e7b0b461d7c287857b004e022403a80a7043d01d62d18075012702fc6e040758dea014453488ed00ea21fa044c20301e5016e2d182f31cf6096a01ec5a3007a131433c403d8b4602bc043803c806f01dc0548009158a022454c8093006e016c5878b170f821b6438d8ae3078e02e43118965199e1a6c58940c5815e0fba05cc6170c8602e421840c18a6a3aa432180b9834e02e426640af85421b6201bcb0f0e1223bc29a8617004e008401b8eb4811302a400482f30e12022449f80ae811300240548ac501262c5c3848b0f0ca6187428c85c115c60f1c06080891626333c4b240c185361afc088870905ae0bcc0608af502320082060c2df07bd024e049817f162502be57a85190b9a0a6c17c86bf0d6e0744088807b11dd021e0438834812712dc17987c109fe110c049887d06620d040f74093990a0bec54c408991de3b3c19e8af480ef02a40048089158a01940498a7d053601dc46c86b715620be40e8815c80ef019467380768127019427f8009158a1c240578f051491022604487090126029c060833901e607442dd8eff0e2e28fa060c0a71289024e27f89c912ca024c0578693153102be1658176812725944e4828d0126092c2608b1715a2251454c4089815e27244b28b13051a173c2cb8d7f011229ac33685f909822c5a044cbbb043a1e3c54c829b18ce365c0448b16815f02bc3c386f0815f258c23a89c4815300245138709026a027c2078bee8147198430d89f4812b233c4568c79116d024e535896518f22722042c951124101ce0b681a7015e12ac054809b01b9010e72c81668043222c01088710146034427d81270d81008601083430042108c28085311122034441080a321362252010c02111d621ec25180d0804301cc051889502b62f740cc80d105ea21ec27d866f0caa135430086110c6a055c830824b0042109c4418043034e064c84b841b01fa040c77e8c0680870344051889500e6056c5ee888b09f6195431a9061049619bc30d8043085d00860518127004101ce01080a300e616ac0934073814622548558890804301cc10e802110f6028c44a80d109f6021425387f4810b03440518895043a044c04988910b560212049cfb31faa333a042c0a3112a08744458871094a34cc82e407381a202140af888b0042))) (q (q (ReplayFast.packedGroup 6 0x8445b640178426005a020c00316662dbc1078b7c807f000423584ff09fa12741b2803f0032003c001804116662dbc5be90b503f6341c282846e808311ac0288b2d16da001c23d8b72807f00640078003167a2e245cb8b75216a08442c990be80030064007800309fe13f424a8b4117362eac5c690b504ea08440208365007e14a45d2804316f203647cb82b50a8616d414782410001010e27f81e904b209045a587b11e1a18fa01fc4fd09fe12545d580031736084485a8b91007e06ec02181d1001a092c4b78fdf0c56170427e892100062e6c77f859e808700fc00184ff0a3e13f428d8b7904ce078437a8d068033000c27f851f09fa146c0f98019092a40645a08b9b007e010c5bc82670426341c48583251211010e00184ff0a3e146c0de8042807f13fc12081e900062e6c5bc82431721006601f84870032015c007805880bf003c27f84fd06ca1274867405989fe07a4235847d17562e8c5bc82131b79006600c803f88fa2d0200cc01908fa2e8a00cc05708d6003c001851f0a3611f45d590cf007e09bc5bc9053007600645d28f311e45015e001847d1735014627f84fd00b500fe02a8f368033084c3e1401396f2000c5cd84ff0a3e13f428d826f1696341c2c783990e69003e009803f001e0df45bc400f801e00fc1be8b40801f00fc1b2801900a211ac001803b001e2e4c5d1821301aa01c429d8ed9217e11f45c2400f8076014400c803f06ca11ac00184e506fa2e6c5d0848904260354007828900e203bc29d85db0e320d6c5d2403f8032004c27f84fd007a015c3a18013000613fc280805916662cdc59c827700be0d2c1d283af07322cec59383bd007e033c1248533033e3d245954059807a000c27f851f09fa140428d836b17260d2c1d7826f169209240e74057965a2dcc1b58b768033006427f84fd16c900665d6851d0a3e146c00c80530142113a028c4e50a36014427f84fd1cd6015c1be849280af004c0018b4117362de45d08ba301aa084c01d800f1e92143c1b288db00e20e641d7853d1696152439a400f968200ec0018b9b042609dc28e84ff0a3e140428d8b6b033e015c1de8ba520a60c7c1d28b4b150a003c22740579682000c5cd80d500c20dac5d640438e7207a200cc4ff0a020dcc7a8401380aa000c27f851f0a02146c0f4867b0ab20d4c1d780788007018c00c801309d2000c164830d008604ec15a805708d613fc27e850100ca12741b2806700b20284034898d169901a60508501007601a45b18b4f17060544094819f02da1d52034c1b7041e07ec05b80d31dde2d9a02ccb6917162e7c5bb80d304fa0162033c4ff206e1ad40f4406580c6015c27f84fd2145018e001804300ae13941fd848880330a0c03180e91ce2006487640638026010c09d8501167e02844c68b288087000c63f80128007015c23e801303e60ad414584ff09fa14045ce830d058a2e845b58b59033e010c01080d1022604dc00185670cbe160c2cd82150432076c34f88171b3221d2021c51d0a3e146c0a2813f16823dfc22740138f261ad427f84fd03d200346838b71061a13fc0f484fd1a0e2d8402b828b0a3a147c7be84c101c6010c5a3801302ce01a40b88b5a80b70034683405789fe13f424a800d00b6015c35a405b89fe13f46874059836e083c7c48f9680af139428d8051811e024406184b1098d013e6838b4c8083010401e400189fa13fc0f4850105aa2cd45b880011a0e03e402c820f0dea25643d3891a808319dc867403d80120034501804f11be00f455d811b1a620d543748a870b5a015c527403d80ca0d0c0208a8700a226ac02788df14062abc0c88d691dda00f2020c0511356280c1aa85ad00ae0104527405780a226ac501878f043a0aec0c840519406013c46f84fb0a3217040288a871d9e009c55d4051809e280c27d85190b82019427f8051149e0a846e080311c92225a028ca03009e237c3b580631575013e0328acd140613ec1f98ce7155d0106036817c80630bbc0b18c98805f007c3af40299a5a007e005801f004b009c021401f801200340108c0105da002c0d38043003e23ac214898f06960d9401b8041004a019c0284025804a027c478806f20e21eaa012cc75085e185c2fd856f1ca223a200fc00b18021ab402180090189002e260801f0012002c012802f001a0c3c5ce802902ea0174356402f801a0bcc014c1e901ed0096004801f0929002e004801f092a313c261857b06120c3400f800b03d240dc33d8551096e01e4528400b898600242bd801f06120c3400681090da2341c6b08c891b92039c0d8890d02c2304480c800a803f002400f83cd001a30bc24d8025031a00340138a94804b110c259811f01fe22d200fcd7b0362007c19e8429131d007e22184b309fe007c24887c717ee2ad200fc0a71af606c4006824b01da352416a86490002025c04a833d00e50036044800d003e263c2848bdb05aa3b1200fc00d003e0094053834304690096006801f068600a40128ff08053003419c801e804b14244d7401f804a003405981d10112007c50784c50b51009600680b309fe382482583db1cee1b4a00fc5091fe233bc5de400d801a163c37a801f1fe20cdc6af401f809e28ea009c06b0329003637a801f001a00c40d381b1005e004c01389a90f8a0094356867c804b027c5848ae5110a2c6c3e4806e801b) (ReplayFast.packedGroup 6 0x8400b8343012a0f3467b8d87029a389a00bc0090022003c1a18095079a005c0108e2f05aa012a00bc00f1da1004e27d85bb05661d3c02881d7006d0046004833d001a008c02d8e7c801f0024008804907b6004c00d8343066a0cf40298095003a003c220801704760f740f3808d00c6028c03481d71b49007604a849b1752410200dc7dd0021004e1a48011801200d4016801d07b6006c0248423084a02d40088013001a1e3c0b48031008100d602483db00ea006c0248425006a059c3c782330126026411c40358036108c0248425071200d2020c4250092010201ac01b0092109400680350083011c0f8807c806b0124018c05b0036108c0248425001a000c01885e3009d00c600680311b8201e40c480210352045402c8ea11b8900c60ac8c6905f2020a00dc009006a00c47e081210092048c006805500360cbc39180050876010200dc01b006a00c402480550646294a00dcfc1006a00c4024812100ee015401083db066e006c0508007002e124c7a480431c8101de01a80311f82048417a81231d72407c0758313076a3f8a02ac00d00aa023c22d808c806b00bc018c0311f8100be39382d5059600d40e3802e80b33acc0bd807700b100f601e83ec80ef026c02f403f807e01fa02ec04f013a02a2029c33d18d9006600c8079008e12f4334860905e62c34001807302b2402201ec4070079010e1e4803c8063014c066401f85e6017200dc42301e1006604f801b00e61f64001801b00e60f6400c80910cad006600c8087000a007c855800c803f00c4052808d003e131412d875e806302140218087000a00c403b846d000500c623582a10061006e00d8087811a021a00ac015043d003e220800e815b02b419c8d45015f293402140ad807a027c0568c750d0102b604f8337007a0d0c1e48d451f9e0a3402140ab83ae01aa030cf3900c102a602786e900a1010602d8d0c801b0034020404d801a0132041c00d0105029e006811c8043003401040a5801a092a051c00d088902860068bd6813b00344a64097801a241204ac00d185d024600688ea811f00343ed408d801a1d1a045c00d0fa902260068adc810b00345084081801a2ba203fc00d115901f600688b680f300344f94077801a27a2039c00d143901c60068a6480d700344b64069801a1be2033c00d1381019600689d080c700343894061801a29ca02fc00d15190166006899a80af00345494055801a1dea028c00d1329013e0068986808f00344624043801a248201bc00d1269009600688e8800b00340108043008e2a940128727160e2c8401b88f70fc625cc16a8155000a00f2012c00d008e00945524047801a0084006843d006e2c8447b8c97000500a616a8028806f0034590803715de01fc21e4037801a00dc552843d19ce00644eb804103ba3bfc74f869d087900de006803715de2c841e3843d09f60302021c00d0082003421e8dad12e5003e150800e8083011c0218041008f2c740018a351a8a19bc30080270ca22c0a021caa1146a0d8417c4041946a274c0e08a7700da25ba000c001034100ee00081748073000429840378002185201ac0010bd100660008d3a802f00043a5401380024052008c0011ced003e00084f0800f103401e40038012003401b87090d022c3a000c0010a36147c00184ff03d2011c2ac81bf1ae9000e00380a1001a000400184ff0a3e13f428d8b771a0e3d0413740078002147428f85010022146c001851f000e09bc00684ff09fa013a003cf4100030064007800309fe13f4000846b0076005c0038b33171e2df485a85471db214ec0098365093a2e6a009c00309fe14047cb807116de00d401c855102562d42003c017007600042358019001e000c27f851f0a36004c0f482410e7206d402090b5000e2e2413a85b103f1001e00190b50a36147c27f81e90e7206d400e82410aa211ac28e850100860144038803902562d3c227800708f62d4a028c53b0a863b642da81f9051e09cc5bd404389fe13f41b2849d158d010601d851b0006147c27f801303d21ce40da826b09fa005c000846b00322cbc0fc8b410b2a127423d85d706ca010a00bc03b00020064007800309fe147c27e851b002e07a4135804100a22cbc59a8b31168212741b2846b09fa0b5415a87a10b2a175c23d804280a3146c001851f09fe07a439c801d04d619ec2a884fd0a0242d41088b89171a127402882fd169e053c5c5405186ca2e3423584ff0a0225ec82990b7170a2e1c0558f23025a175c0288b4e808300ec28d80030a3e13fc00c801703d21ce400e826b0cf61544000846b001e13f42808b97166642d45cd849d06ca435482990b717322e5405580411e4604b42eb8b5100a3151464f4041800613fc280814f05fa2d4201dc03b037e01542ac403f801a021201dc00300262e6c001801316de0064599803b001e2e5c00b800108d611ec1ae8b92802713f400c8017000211ac00184ff0a3e146c0208013165e42fc5a08595093a00fc23d85d706ca09bc021cb3906b642f2009c00109fa006400b804108d6003c00184ff0a3e146c85a801317122e3424e803f08f60d941378b851f2e14ec2ed8f2320a62e1a009c00109fa006400b8041007611ac27f90bf0b1a3b642a4853b22260d9402f849d1986004a020c46b0032003c5968b6d16ea001c5b9847b16f1005e0208017165a)) (q (ReplayFast.packedGroup 4 0x624201802a800b0084037804d00ce00140488025009a019c1798d311f86015c0dc81571b421ba40384005800616ac0068003005e015c69882f90de604440e880230b8e01ec0334003800e004c0058003000a0222001c003078e001c63a9040801702140038073000631d43ec9048800b23940104003801600140408015014a10fc003806f00060f642f54015800e005c00982d7013e006c03780210116046402285bf002a180401e401b8026027c0058005001a230c035400b802e00ec00f800b05e635841498312802f027c03280ab05f2004e0098011002d004e009801780f2017c0c483c71eda17fc0108017000e015a00bce110005004e014800185423abc0178dc10f1e004c000816509062182009c78f045208cc2634011805e07040088013001d00460078007014e025c036803e801f013c0038c75015d001e013801703d2009c0048017000e0034008800f00860072003c02d00360eb400d802d075e002401880170022003c1ea8c29001a001c73e4031805a006c1d680ea805b006c00883cc800f008427b866f00ba186c0ee809f008e001c537402383ba02b200ec09f00c2019200dc01b0012005c008849c803700240078032802f002400782d5001200840088017068602541e68cf7003630b40a78e268037004484f80110012) (ReplayFast.packedGroup 1 0x2400380030002003a001c001000600e463a8427003100060058021000a046401590a50dde0004008400b8042001408c8d310232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25561 : (runProg 6 (evenMask 217) (s25561,get4 s25561 0) p25561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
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
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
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
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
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
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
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
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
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
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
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
  have good : Claims4 f s25561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4757 u76 76) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R Z5359 u90 90),Z961,Z961⟩,⟨Z2254,Z6794,Z2254,Z2254⟩,⟨Z3713,(R (R Z7650 u28 28) u52 52),Z3713,Z3713⟩⟩,⟨⟨Z194,(R (R Z4878 u76 76) u109 109),Z194,Z194⟩,⟨(R u71 Z1161 71),Z5526,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u119 Z2651 119),Z6948,(R u119 Z2651 119),(R u119 Z2651 119)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5062 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1577 u32 32) u63 63),Z5775,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7163 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4208⟩,⟨⟨Z682,(R Z5202 u90 90),Z682,Z682⟩,⟨(R u98 Z1860 98),(R Z6410 u28 28),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z3469,(R Z7419 u108 108),Z3469,Z3469⟩,(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4782 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R (R Z5391 u90 90) u109 109),Z1028,Z1028⟩,⟨(R (R Z2321 u47 47) u61 61),Z6818,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3775,(R (R Z7752 u28 28) u52 52),Z3775,Z3775⟩⟩,⟨⟨Z270,(R Z4910 u84 84),Z270,Z270⟩,⟨(R u121 Z1274 121),Z5575,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z6999 u28 28) u52 52),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨Z473,(R (R Z5086 u84 84) u90 90),Z473,Z473⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5848 u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u126 Z3207 126),(R Z7223 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z5250 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z6594 u52 52) u95 95),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨Z3521,(R Z7503 u95 95),Z3521,Z3521⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4805 u76 76) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5424 u112 112),Z1076,Z1076⟩,⟨(R u121 Z2535 121),(R (R Z6879 u52 52) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3826,(R (R Z7844 u52 52) u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z321 71),(R Z4947 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R Z5682 u109 109),Z1369,Z1369⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7062,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,(R Z4092 u109 109)⟩,⟨⟨Z548,(R (R Z5131 u84 84) u112 112),Z548,Z548⟩,⟨(R u98 Z1754 98),(R Z6022 u52 52),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z3355,Z7300,Z3355,Z3355⟩,(R Z4300 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2035,Z6731,Z2035,Z2035⟩,⟨Z3570,(R Z7532 u95 95),Z3570,Z3570⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4843 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,Z5468,Z1119,Z1119⟩,⟨(R u98 Z2596 98),Z6903,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3863⟩,⟨⟨(R u71 Z362 71),Z5010,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1490,(R Z5728 u109 109),Z1490,Z1490⟩,⟨(R u57 Z2947 57),Z7095,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4147 u84 84)⟩,⟨⟨Z625,(R (R (R Z5165 u84 84) u109 109) u112 112),Z625,Z625⟩,⟨(R u107 Z1805 107),Z6294,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z3415,(R Z7356 u28 28),Z3415,Z3415⟩,Z4380⟩,⟨⟨Z887,(R (R Z5320 u90 90) u112 112),Z887,Z887⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6757,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3647,(R (R Z7595 u28 28) u52 52),Z3647,Z3647⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4762 u76 76) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R Z5366 u90 90) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2258,Z6799,Z2258,Z2258⟩,⟨Z3733,(R (R Z7695 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4885 u76 76) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5534 u109 109),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2663 u123 123),(R Z6957 u52 52),(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u65 Z428 65),(R Z5067 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1644 96),(R (R Z5817 u109 109) u112 112),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3071,(R Z7178 u28 28),Z3071,Z3071⟩,(R Z4224 u109 109)⟩,⟨⟨Z690,Z5210,Z690,Z690⟩,⟨Z1873,Z6430,Z1873,Z1873⟩,⟨Z3495,(R Z7454 u95 95),Z3495,Z3495⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4788 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z5397 u90 90) u112 112),Z1051,Z1051⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6837 u52 52),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3782,(R (R Z7761 u28 28) u52 52),Z3782,Z3782⟩⟩,⟨⟨Z291,(R Z4915 u84 84),Z291,Z291⟩,⟨(R u121 Z1280 121),(R Z5655 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u119 Z2749 119),(R (R Z7032 u52 52) u108 108),(R u119 Z2749 119),(R u119 Z2749 119)⟩,(R Z4034 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5092 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),Z5958,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3318,(R Z7244 u108 108),Z3318,Z3318⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z771,Z5254,Z771,Z771⟩,⟨(R u98 Z1957 98),(R Z6681 u52 52),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3528,(R Z7510 u52 52),Z3528,Z3528⟩,Z4576⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4814 u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1088,(R Z5446 u109 109),Z1088,Z1088⟩,⟨(R u121 Z2544 121),Z6887,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨Z334,Z4956,Z334,Z334⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5688 u112 112),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R Z7072 u28 28),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2899 u52 52) u54 54) u55 55) 56) u64 64)⟩,Z4115⟩,⟨⟨Z555,(R Z5138 u84 84),Z555,Z555⟩,⟨(R u98 Z1758 98),Z6074,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z3373,Z7308,Z3373,Z3373⟩,Z4316⟩,⟨⟨(R u65 Z853 65),(R Z5290 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u56 Z2047 56),Z6735,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3593,(R Z7559 u52 52),Z3593,Z3593⟩,(R Z4655 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4852 u76 76) u112 112),Z141,Z141⟩,⟨Z1125,(R Z5482 u109 109),Z1125,Z1125⟩,⟨Z2608,Z6918,Z2608,Z2608⟩,Z3873⟩,⟨⟨(R u71 Z366 71),Z5019,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1498 u125 125),(R Z5736 u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 Z2953 121),Z7100,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R Z650 u109 109),(R (R Z5173 u84 84) u112 112),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1825,(R Z6334 u108 108),Z1825,Z1825⟩,⟨Z3427,Z7377,Z3427,Z3427⟩,(R Z4392 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5325 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2159 u46 46),Z6766,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3658,(R Z7616 u52 52),Z3658,Z3658⟩,(R (R Z4735 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4768 u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z5371 u90 90),Z976,Z976⟩,⟨Z2262,(R Z6804 u52 52),Z2262,Z2262⟩,⟨Z3739,(R Z7716 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1210 96),(R Z5544 u112 112),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2706,Z6976,Z2706,Z2706⟩,(R Z3996 u76 76)⟩,⟨⟨Z440,(R (R Z5076 u84 84) u90 90),Z440,Z440⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5823 u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7195,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4239⟩,⟨⟨Z700,Z5216,Z700,Z700⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6486 u52 52),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z3503,Z7489,Z3503,Z3503⟩,Z4535⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4793 u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,(R Z5403 u90 90),Z1058,Z1058⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6846 u28 28) u52 52),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3787,(R (R Z7780 u52 52) u95 95),Z3787,Z3787⟩⟩,⟨⟨Z296,Z4923,Z296,Z296⟩,⟨(R Z1312 u28 28),(R Z5664 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2770 u125 125),Z7040,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4044 u76 76)⟩,⟨⟨Z493,(R Z5097 u84 84),Z493,Z493⟩,⟨(R u98 Z1741 98),Z5982,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z3326,(R Z7274 u108 108),Z3326,Z3326⟩,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u96 Z798 96),(R Z5261 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1966,Z6715,Z1966,Z1966⟩,⟨Z3545,Z7517,Z3545,Z3545⟩,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4819 u76 76) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5454,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2551 121),(R Z6891 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3837⟩,⟨⟨(R u7 Z338 7),Z4967,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5696,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7078 u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4124 u84 84)⟩,⟨⟨Z564,(R Z5144 u84 84),Z564,Z564⟩,⟨(R u98 Z1762 98),Z6126,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z3382,(R Z7316 u108 108),Z3382,Z3382⟩,(R Z4339 u109 109)⟩,⟨⟨Z864,(R Z5296 u112 112),Z864,Z864⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6739 u95 95),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3609,Z7581,Z3609,Z3609⟩,(R Z4666 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4857 u76 76),Z164,Z164⟩,⟨Z1129,(R Z5490 u112 112),Z1129,Z1129⟩,⟨(R Z2637 u52 52),Z6925,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3877⟩,⟨⟨(R u71 Z370 71),(R Z5040 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1536 126),(R (R Z5761 u109 109) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7118 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4170 u84 84)⟩,⟨⟨Z654,(R Z5185 u84 84),Z654,Z654⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6362 u28 28),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3439,Z7398,Z3439,Z3439⟩,Z4404⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5335 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z2171 98),Z6779,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3677,(R (R Z7628 u52 52) u108 108),Z3677,Z3677⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4776 u76 76) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5377 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6812,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3760,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3760,Z3760⟩⟩,⟨⟨Z266,(R (R Z4905 u84 84) u90 90),Z266,Z266⟩,⟨(R u57 Z1239 57),(R Z5564 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2716 u84 84),(R Z6988 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4012 u76 76)⟩,⟨⟨Z456,(R (R (R Z5081 u84 84) u90 90) u112 112),Z456,Z456⟩,⟨Z1659,(R Z5838 u112 112),Z1659,Z1659⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7208,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4258 u90 90)⟩,⟨⟨Z704,Z5229,Z704,Z704⟩,⟨Z1924,(R Z6518 u108 108),Z1924,Z1924⟩,⟨Z3510,Z7494,Z3510,Z3510⟩,(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4799 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1072,(R Z5410 u90 90),Z1072,Z1072⟩,⟨(R u57 Z2509 57),(R Z6867 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3805,(R Z7823 u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u7 Z316 7),(R Z4937 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z5668,Z1358,Z1358⟩,⟨(R u126 Z2815 126),(R Z7044 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4064⟩,⟨⟨(R Z519 u43 43),(R Z5105 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u98 Z1750 98),Z6002,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z3337,(R (R Z7288 u52 52) u108 108),Z3337,Z3337⟩,(R Z4294 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5270 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z6719,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3564,(R Z7525 u28 28),Z3564,Z3564⟩,(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4838 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R (R Z2582 u52 52) u54 54),Z6896,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3859⟩,⟨⟨(R u7 Z342 7),(R Z4994 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z5712,Z1461,Z1461⟩,⟨(R u57 Z2940 57),(R Z7085 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4130 u84 84)⟩,⟨⟨Z609,(R Z5151 u84 84),Z609,Z609⟩,⟨(R Z1787 u43 43),(R Z6226 u52 52),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z3388,(R Z7330 u52 52),Z3388,Z3388⟩,Z4346⟩,⟨⟨Z877,(R Z5315 u90 90),Z877,Z877⟩,⟨(R u57 Z2089 57),Z6750,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩,Z4679⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4864 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),Z5501,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2643,Z6933,Z2643,Z2643⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z392 1),(R (R Z5057 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1564,(R Z5769 u112 112),Z1564,Z1564⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7133 u28 28) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5197 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1850,(R Z6394 u52 52),Z1850,Z1850⟩,⟨Z3447,(R Z7407 u108 108),Z3447,Z3447⟩,Z4415⟩,⟨⟨Z940,(R (R Z5355 u90 90) u109 109),Z940,Z940⟩,⟨(R u111 (R u107 Z2228 107) 111),Z6786,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3707,(R Z7641 u52 52),Z3707,Z3707⟩,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4758 u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5361 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2255,Z6795,Z2255,Z2255⟩,⟨Z3715,Z7668,Z3715,Z3715⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4881 u76 76) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5527,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u119 Z2652 119),(R Z6949 u28 28),(R u119 Z2652 119),(R u119 Z2652 119)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5063 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1578 u32 32) u63 63),Z5777,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u57 Z3020 57),(R Z7165 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4211⟩,⟨⟨Z683,(R Z5203 u90 90),Z683,Z683⟩,⟨Z1863,(R Z6414 u95 95),Z1863,Z1863⟩,⟨Z3471,Z7437,Z3471,Z3471⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4784 u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z5392 u90 90) u109 109),Z1032,Z1032⟩,⟨(R u126 Z2391 126),(R Z6825 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3776,(R Z7754 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z287,(R Z4911 u84 84),Z287,Z287⟩,⟨(R u121 Z1276 121),Z5579,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7017,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4026 u76 76)⟩,⟨⟨Z484,(R Z5088 u84 84),Z484,Z484⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5855,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u126 Z3208 126),Z7227,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4274 u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z5251 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z6646 u52 52),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨Z3522,Z7505,Z3522,Z3522⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4806 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5425,Z1077,Z1077⟩,⟨(R u121 Z2538 121),Z6884,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3827⟩,⟨⟨(R u71 Z325 71),(R Z4948 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z5683 u109 109),Z1370,Z1370⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z7064 u108 108),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩,Z4098⟩,⟨⟨Z550,(R Z5132 u84 84),Z550,Z550⟩,⟨(R u98 Z1755 98),Z6029,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z3357,Z7301,Z3357,Z3357⟩,(R Z4306 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5285 u109 109) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,Z6732,Z2041,Z2041⟩,⟨Z3572,Z7547,Z3572,Z3572⟩,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,Z5469,Z1121,Z1121⟩,⟨(R u98 Z2598 98),Z6905,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3864⟩,⟨⟨(R u71 Z363 71),(R Z5014 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5730 u109 109),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7096,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4150 u84 84)⟩,⟨⟨Z631,(R (R Z5166 u84 84) u109 109),Z631,Z631⟩,⟨(R Z1814 u103 103),Z6298,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z3422,(R Z7357 u28 28),Z3422,Z3422⟩,Z4382⟩,⟨⟨Z897,(R Z5321 u90 90),Z897,Z897⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3649,(R (R Z7601 u95 95) u108 108),Z3649,Z3649⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4763 u76 76) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R Z5367 u90 90),Z969,Z969⟩,⟨Z2259,Z6800,Z2259,Z2259⟩,⟨Z3735,(R Z7698 u95 95),Z3735,Z3735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4887 u76 76) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5535 u112 112),Z1182,Z1182⟩,⟨Z2694,(R Z6961 u28 28),Z2694,Z2694⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z5068 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1646 96),(R (R Z5818 u109 109) u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7181,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4226 u112 112)⟩,⟨⟨Z692,Z5212,Z692,Z692⟩,⟨Z1876,(R Z6434 u108 108),Z1876,Z1876⟩,⟨Z3498,Z7469,Z3498,Z3498⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4789 u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R (R Z5398 u90 90) u112 112),Z1053,Z1053⟩,⟨Z2472,(R Z6841 u28 28),Z2472,Z2472⟩,⟨Z3783,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z293,(R Z4916 u84 84),Z293,Z293⟩,⟨(R Z1282 u90 90),Z5657,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u119 Z2757 119),Z7037,(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R Z4036 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5094 u84 84) u109 109),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),Z5970,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z3319,(R Z7252 u28 28),Z3319,Z3319⟩,(R (R Z4284 u90 90) u109 109)⟩,⟨⟨(R Z779 u32 32),Z5256,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1961 98),(R Z6682 u52 52),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z3530,(R Z7512 u28 28),Z3530,Z3530⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4815 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5447 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2547 121),Z6888,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3831⟩,⟨⟨(R u7 Z335 7),(R Z4959 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5689 u112 112),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R Z7073 u95 95),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2900 u52 52) u54 54) u55 55) 56) u64 64)⟩,Z4116⟩,⟨⟨Z557,(R (R Z5141 u84 84) u112 112),Z557,Z557⟩,⟨(R u98 Z1759 98),(R Z6094 u52 52),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z3375,Z7309,Z3375,Z3375⟩,Z4322⟩,⟨⟨(R u65 Z854 65),(R Z5292 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2052,Z6736,Z2052,Z2052⟩,⟨Z3595,(R (R Z7562 u52 52) u108 108),Z3595,Z3595⟩,(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z161,(R Z4853 u76 76),Z161,Z161⟩,⟨Z1126,(R Z5486 u109 109),Z1126,Z1126⟩,⟨Z2613,Z6919,Z2613,Z2613⟩,Z3874⟩,⟨⟨(R u71 Z367 71),(R (R Z5029 u109 109) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5738,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5174 u84 84) u112 112),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1827,(R Z6342 u52 52),Z1827,Z1827⟩,⟨Z3428,Z7378,Z3428,Z3428⟩,(R Z4394 u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z5328 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6768,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3671,(R Z7619 u108 108),Z3671,Z3671⟩,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4769 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5374 u90 90) u109 109),Z982,Z982⟩,⟨(R Z2264 u43 43),Z6807,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3756,(R Z7723 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z247,(R Z4896 u76 76),Z247,Z247⟩,⟨(R u96 Z1222 96),Z5549,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2713 u120 120),(R Z6978 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4002 u76 76)⟩,⟨⟨Z446,(R (R Z5077 u84 84) u90 90),Z446,Z446⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5826 u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z7198 u108 108),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,Z4248⟩,⟨⟨Z701,Z5218,Z701,Z701⟩,⟨(R (R Z1921 u103 103) u109 109),Z6506,(R (R Z1921 u103 103) u109 109),(R (R Z1921 u103 103) u109 109)⟩,⟨Z3505,Z7490,Z3505,Z3505⟩,Z4539⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4794 u76 76) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R Z5404 u90 90),Z1064,Z1064⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6849 u95 95),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3789,(R Z7782 u95 95),Z3789,Z3789⟩⟩,⟨⟨Z297,Z4927,Z297,Z297⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5665 u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2803 126),Z7041,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4056⟩,⟨⟨Z514,(R Z5098 u84 84),Z514,Z514⟩,⟨(R u98 Z1743 98),Z5986,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z3328,(R Z7276 u52 52),Z3328,Z3328⟩,(R Z4290 u90 90)⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5262,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u98 Z1968 98),Z6716,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3546,(R Z7518 u108 108),Z3546,Z3546⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4820 u76 76),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1103,(R Z5456 u109 109),Z1103,Z1103⟩,⟨Z2556,(R Z6892 u95 95),Z2556,Z2556⟩,Z3839⟩,⟨⟨(R u7 Z339 7),(R Z4971 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1427 96),Z5703,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u57 Z2935 57),Z7082,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z567 u28 28),(R Z5146 u84 84),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u98 Z1763 98),Z6142,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩,(R Z4340 u109 109)⟩,⟨⟨Z866,Z5301,Z866,Z866⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6743,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3610,(R Z7584 u108 108),Z3610,Z3610⟩,(R Z4667 u112 112)⟩⟩,⟨⟨⟨Z165,(R (R Z4861 u76 76) u112 112),Z165,Z165⟩,⟨(R u7 Z1132 7),(R Z5492 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6926,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩,Z3878⟩,⟨⟨Z386,Z5045,Z386,Z386⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5762 u109 109),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2965,(R Z7124 u108 108),Z2965,Z2965⟩,(R Z4171 u84 84)⟩,⟨⟨Z657,(R Z5188 u84 84),Z657,Z657⟩,⟨(R u98 Z1845 98),Z6374,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3443,Z7400,Z3443,Z3443⟩,Z4407⟩,⟨⟨Z917,(R Z5338 u90 90),Z917,Z917⟩,⟨(R u98 Z2180 98),Z6780,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3679,Z7637,Z3679,Z3679⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4777 u76 76) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5378 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6813,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3762,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3762,Z3762⟩⟩,⟨⟨Z267,(R Z4906 u84 84),Z267,Z267⟩,⟨(R u57 Z1242 57),(R Z5566 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6990 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z459,(R (R Z5082 u84 84) u90 90),Z459,Z459⟩,⟨(R u1 Z1672 1),(R Z5839 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z3204 126),(R Z7211 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u7 Z707 7),Z5233,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z6526 u52 52),Z1928,Z1928⟩,⟨Z3512,(R Z7497 u108 108),Z3512,Z3512⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4801 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1073,(R Z5413 u90 90),Z1073,Z1073⟩,⟨(R u57 Z2512 57),(R Z6870 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3806,(R Z7825 u52 52),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z317 7),(R Z4940 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1359,Z5670,Z1359,Z1359⟩,⟨(R u126 Z2816 126),(R Z7049 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4068⟩,⟨⟨(R u107 Z535 107),(R (R Z5108 u84 84) u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u98 Z1751 98),Z6006,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z3351,Z7293,Z3351,Z3351⟩,(R Z4295 u90 90)⟩,⟨⟨(R u1 Z823 1),Z5271,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z6720,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3566,(R Z7526 u28 28),Z3566,Z3566⟩,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5465 u109 109),Z1114,Z1114⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),(R Z6897 u108 108),(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3860⟩,⟨⟨(R u7 Z343 7),(R Z4995 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5713,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2941 57),(R Z7086 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4131 u84 84)⟩,⟨⟨Z615,(R Z5152 u84 84),Z615,Z615⟩,⟨Z1788,Z6238,Z1788,Z1788⟩,⟨Z3390,(R Z7333 u28 28),Z3390,Z3390⟩,Z4355⟩,⟨⟨Z879,(R Z5316 u90 90),Z879,Z879⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6751,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩,Z4688⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4866 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),Z5522,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u119 Z2645 119),Z6939,(R u119 Z2645 119),(R u119 Z2645 119)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5058 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1565,(R Z5770 u112 112),Z1565,Z1565⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7141 u95 95) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4191 u90 90)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5198 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1854,Z6402,Z1854,Z1854⟩,⟨Z3454,Z7412,Z3454,Z3454⟩,Z4416⟩,⟨⟨Z941,(R (R Z5356 u90 90) u112 112),Z941,Z941⟩,⟨(R u111 (R u107 Z2233 107) 111),Z6787,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨Z3708,(R Z7646 u28 28),Z3708,Z3708⟩,(R (R Z4753 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5363 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2256,(R Z6796 u28 28),Z2256,Z2256⟩,⟨Z3725,Z7673,Z3725,Z3725⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4883 u76 76) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z5528,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2655,Z6954,Z2655,Z2655⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u65 Z424 65),(R (R Z5065 u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u63 63),Z5781,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z3022 57),(R (R Z7168 u52 52) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4212⟩,⟨⟨Z687,(R Z5204 u90 90),Z687,Z687⟩,⟨(R Z1869 u108 108),Z6422,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4785 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5393 u90 90) u109 109),Z1044,Z1044⟩,⟨(R u126 Z2393 126),(R Z6829 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3778,(R (R Z7757 u28 28) u52 52),Z3778,Z3778⟩⟩,⟨⟨Z288,(R (R Z4913 u84 84) u109 109),Z288,Z288⟩,⟨(R u121 Z1277 121),Z5582,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7018 u108 108),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5090 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),Z5864,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z3209 126),(R Z7228 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4276 u90 90)⟩,⟨⟨(R u7 Z722 7),Z5252,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1951 98),(R Z6666 u52 52),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3524,Z7507,Z3524,Z3524⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4807 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z5443,Z1079,Z1079⟩,⟨(R u121 Z2541 121),Z6885,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3828⟩,⟨⟨(R u71 Z328 71),(R Z4950 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,(R Z5685 u109 109),Z1375,Z1375⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7068,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩,Z4108⟩,⟨⟨Z551,(R Z5134 u84 84),Z551,Z551⟩,⟨(R u98 Z1756 98),Z6030,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z3359,(R Z7303 u108 108),Z3359,Z3359⟩,(R Z4307 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5286 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u56 Z2042 56),Z6733,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3575,(R Z7548 u108 108),Z3575,Z3575⟩,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4845 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1123,Z5471,Z1123,Z1123⟩,⟨(R u98 Z2602 98),Z6906,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3866⟩,⟨⟨(R u71 Z364 71),Z5015,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5732 u112 112),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u121 Z2951 121),(R Z7097 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4152 u84 84)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5170 u84 84) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1818,(R Z6310 u28 28),Z1818,Z1818⟩,⟨Z3424,(R (R Z7358 u28 28) u108 108),Z3424,Z3424⟩,Z4384⟩,⟨⟨Z909,(R Z5322 u90 90),Z909,Z909⟩,⟨Z2136,Z6764,Z2136,Z2136⟩,⟨Z3651,Z7613,Z3651,Z3651⟩,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4764 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5368 u90 90),Z971,Z971⟩,⟨Z2260,Z6801,Z2260,Z2260⟩,⟨Z3737,Z7713,Z3737,Z3737⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4889 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1195 56),Z5540,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2695,(R Z6967 u108 108),Z2695,Z2695⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z5071 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1649 96),(R (R Z5819 u109 109) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7188,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4228 u112 112)⟩,⟨⟨Z693,(R Z5214 u109 109),Z693,Z693⟩,⟨Z1879,(R Z6442 u52 52),Z1879,Z1879⟩,⟨Z3500,(R Z7481 u52 52),Z3500,Z3500⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,(R (R Z5399 u90 90) u112 112),Z1054,Z1054⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6843 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3784,(R Z7777 u95 95),Z3784,Z3784⟩⟩,⟨⟨Z294,(R Z4919 u84 84),Z294,Z294⟩,⟨(R (R Z1310 u28 28) u30 30),Z5658,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u119 Z2758 119),Z7038,(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z491 u90 90),(R (R Z5095 u84 84) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1704 65),Z5974,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3322,(R (R Z7253 u28 28) u108 108),Z3322,Z3322⟩,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z780,Z5258,Z780,Z780⟩,⟨(R u98 Z1962 98),(R (R Z6694 u52 52) u108 108),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z3531,(R Z7513 u95 95),Z3531,Z3531⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4816 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1099 u54 54),Z5448,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u121 Z2548 121),Z6889,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3833⟩,⟨⟨(R u7 Z336 7),Z4960,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u123 123),(R Z5691 u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),Z7075,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩,(R Z4122 u84 84)⟩,⟨⟨Z559,(R Z5142 u84 84),Z559,Z559⟩,⟨(R u98 Z1760 98),Z6114,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z3376,(R Z7310 u28 28),Z3376,Z3376⟩,Z4330⟩,⟨⟨(R u65 Z856 65),(R Z5293 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6737,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3596,(R Z7568 u28 28),Z3596,Z3596⟩,(R Z4658 u112 112)⟩⟩,⟨⟨⟨Z162,(R Z4854 u76 76),Z162,Z162⟩,⟨Z1127,(R Z5488 u112 112),Z1127,Z1127⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6922 u28 28),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3875⟩,⟨⟨(R u71 Z368 71),(R Z5030 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5739,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2962 121),(R Z7103 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4164 u84 84) u112 112)⟩,⟨⟨Z652,(R (R Z5176 u84 84) u112 112),Z652,Z652⟩,⟨Z1836,Z6350,Z1836,Z1836⟩,⟨Z3430,Z7383,Z3430,Z3430⟩,(R Z4396 u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5329 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6769 u28 28),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3674,(R Z7623 u108 108),Z3674,Z3674⟩,(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4772 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5375 u90 90) u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2266 u43 43),(R Z6808 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3758,(R Z7725 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z261,(R Z4899 u76 76),Z261,Z261⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5559 u109 109) u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6980 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4004 u76 76)⟩,⟨⟨Z452,(R (R Z5078 u84 84) u90 90),Z452,Z452⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5830 u109 109),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),Z7203,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,(R Z4254 u90 90)⟩,⟨⟨Z702,Z5220,Z702,Z702⟩,⟨(R Z1922 u109 109),Z6510,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩,Z4540⟩⟩,⟨⟨⟨Z35,(R (R Z4795 u76 76) u90 90),Z35,Z35⟩,⟨Z1067,(R Z5406 u90 90),Z1067,Z1067⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6852 u95 95) u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3801,(R (R Z7789 u52 52) u95 95),Z3801,Z3801⟩⟩,⟨⟨Z298,Z4931,Z298,Z298⟩,⟨Z1341,Z5666,Z1341,Z1341⟩,⟨(R u126 Z2806 126),Z7042,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4058 u90 90)⟩,⟨⟨(R Z515 u43 43),(R Z5100 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u98 Z1746 98),(R Z5990 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z3331,(R Z7283 u108 108),Z3331,Z3331⟩,(R Z4291 u90 90)⟩,⟨⟨Z811,Z5266,Z811,Z811⟩,⟨(R u98 Z1969 98),Z6717,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3550,(R Z7520 u52 52),Z3550,Z3550⟩,(R Z4628 u109 109)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4821 u76 76),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1105,(R Z5457 u112 112),Z1105,Z1105⟩,⟨Z2560,Z6894,Z2560,Z2560⟩,Z3840⟩,⟨⟨(R u7 Z340 7),Z4977,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5710 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2936 57),Z7083,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z572 u28 28),(R (R Z5149 u84 84) u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u98 Z1764 98),(R Z6154 u108 108),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z3385,Z7325,Z3385,Z3385⟩,(R Z4342 u112 112)⟩,⟨⟨Z873,Z5305,Z873,Z873⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6744 u108 108),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3611,(R Z7586 u52 52),Z3611,Z3611⟩,(R Z4668 u112 112)⟩⟩,⟨⟨⟨Z166,(R Z4862 u76 76),Z166,Z166⟩,⟨(R u7 Z1135 7),Z5494,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u119 Z2640 119),(R Z6928 u108 108),(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3879⟩,⟨⟨Z387,Z5049,Z387,Z387⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5766 u109 109),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7128 u28 28) u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4172 u84 84)⟩,⟨⟨Z663,(R Z5193 u90 90),Z663,Z663⟩,⟨(R u98 Z1847 98),Z6382,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3445,Z7404,Z3445,Z3445⟩,Z4408⟩,⟨⟨Z926,(R Z5352 u90 90),Z926,Z926⟩,⟨(R Z2185 u108 108),Z6782,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3690,Z7638,Z3690,Z3690⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4778 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5380 u90 90),Z1023,Z1023⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z6814 u108 108),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3763,(R Z7749 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z268,(R Z4907 u84 84),Z268,Z268⟩,⟨(R u57 Z1245 57),(R Z5567 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6996 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨Z461,(R (R Z5083 u84 84) u90 90),Z461,Z461⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5841 u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u126 Z3205 126),(R Z7217 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4270 u90 90)⟩,⟨⟨(R u7 Z710 7),Z5247,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R Z6562 u28 28) u52 52),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z3515,(R Z7499 u52 52),Z3515,Z3515⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4802 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z5419,Z1074,Z1074⟩,⟨(R u57 Z2515 57),(R Z6874 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3808,(R (R Z7828 u52 52) u108 108),Z3808,Z3808⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4945 u90 90) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R Z5680 u109 109) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2818 126),Z7054,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4082⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5128 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u98 Z1752 98),Z6010,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z3352,Z7294,Z3352,Z3352⟩,(R Z4296 u90 90)⟩,⟨⟨(R u65 Z840 65),Z5272,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z6724,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3568,(R (R Z7527 u28 28) u108 108),Z3568,Z3568⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4841 u76 76) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R Z5466 u112 112),Z1115,Z1115⟩,⟨(R u98 Z2589 98),(R Z6899 u52 52),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3861⟩,⟨⟨(R u7 Z344 7),Z4996,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5715,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2945 57),Z7090,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4142 u84 84)⟩,⟨⟨Z618,(R Z5153 u84 84),Z618,Z618⟩,⟨(R Z1790 u43 43),Z6245,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z3412,Z7346,Z3412,Z3412⟩,Z4363⟩,⟨⟨Z882,(R Z5317 u90 90),Z882,Z882⟩,⟨(R u121 Z2117 121),Z6753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3644,(R Z7592 u28 28),Z3644,Z3644⟩,Z4695⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4876 u76 76) u109 109) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5524 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u119 Z2646 119),Z6940,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3966⟩,⟨⟨(R u65 Z415 65),(R Z5059 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u32 32),(R Z5772 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7153,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4192 u90 90)⟩,⟨⟨Z679,(R (R Z5200 u90 90) u109 109),Z679,Z679⟩,⟨(R u98 Z1856 98),Z6406,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z3456,(R Z7413 u28 28),Z3456,Z3456⟩,Z4474⟩,⟨⟨Z943,(R Z5357 u90 90),Z943,Z943⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6789 u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3710,(R Z7647 u28 28),Z3710,Z3710⟩,(R (R Z4754 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4761 u76 76) u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5365 u90 90) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2257,(R Z6797 u95 95),Z2257,Z2257⟩,⟨Z3729,(R (R Z7683 u52 52) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4884 u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5530,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u119 Z2658 119),(R Z6955 u108 108),(R u119 Z2658 119),(R u119 Z2658 119)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z427 65),(R (R Z5066 u84 84) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1643 96),Z5784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 Z3033 57),Z7174,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4216⟩,⟨⟨Z689,(R Z5206 u90 90),Z689,Z689⟩,⟨Z1871,Z6426,Z1871,Z1871⟩,⟨Z3489,(R Z7448 u28 28),Z3489,Z3489⟩,Z4500⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4787 u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R (R Z5395 u90 90) u109 109),Z1049,Z1049⟩,⟨(R u126 Z2394 126),(R Z6835 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3780,(R (R Z7759 u28 28) u108 108),Z3780,Z3780⟩⟩,⟨⟨Z290,(R (R Z4914 u84 84) u112 112),Z290,Z290⟩,⟨(R u121 Z1279 121),Z5653,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7029 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z5091 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7241,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z758,Z5253,Z758,Z758⟩,⟨(R u98 Z1955 98),(R Z6673 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z3527,(R Z7508 u108 108),Z3527,Z3527⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4811 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z5444,Z1082,Z1082⟩,⟨(R u121 Z2542 121),Z6886,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4954,(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1381,(R Z5687 u112 112),Z1381,Z1381⟩,⟨(R (R u119 (R Z2874 u103 103) 119) u120 120),Z7069,(R (R u119 (R Z2874 u103 103) 119) u120 120),(R (R u119 (R Z2874 u103 103) 119) u120 120)⟩,Z4114⟩,⟨⟨Z553,(R Z5136 u84 84),Z553,Z553⟩,⟨(R u98 Z1757 98),Z6046,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z3372,Z7307,Z3372,Z3372⟩,(R Z4308 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5288 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u56 Z2044 56),Z6734,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3589,(R Z7557 u108 108),Z3589,Z3589⟩,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4847 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1124,(R (R Z5481 u109 109) u112 112),Z1124,Z1124⟩,⟨(R u98 Z2605 98),Z6910,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3868⟩,⟨⟨(R u71 Z365 71),Z5016,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5733 u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u121 Z2952 121),(R Z7098 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5172 u84 84) u112 112),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1823,Z6322,Z1823,Z1823⟩,⟨Z3425,(R (R Z7360 u28 28) u52 52),Z3425,Z3425⟩,(R Z4391 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5323 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6765,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3653,(R Z7614 u108 108),Z3653,Z3653⟩,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4766 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5369 u90 90),Z973,Z973⟩,⟨Z2261,(R Z6802 u108 108),Z2261,Z2261⟩,⟨Z3738,(R Z7714 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4890 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u32 32),(R Z5543 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2700,(R Z6972 u28 28),Z2700,Z2700⟩,(R Z3992 u76 76)⟩,⟨⟨Z436,(R (R Z5073 u84 84) u90 90),Z436,Z436⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5821 u109 109) u112 112),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7192 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4235⟩,⟨⟨Z699,(R Z5215 u112 112),Z699,Z699⟩,⟨Z1903,Z6450,Z1903,Z1903⟩,⟨Z3501,(R (R Z7484 u52 52) u108 108),Z3501,Z3501⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R (R Z5401 u90 90) u112 112),Z1056,Z1056⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3786,(R (R Z7778 u95 95) u108 108),Z3786,Z3786⟩⟩,⟨⟨Z295,(R Z4921 u90 90),Z295,Z295⟩,⟨(R (R Z1311 u28 28) u30 30),Z5661,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u119 Z2761 119),Z7039,(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4043 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5096 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u98 Z1740 98),Z5978,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z3323,Z7273,Z3323,Z3323⟩,(R (R Z4287 u90 90) u112 112)⟩,⟨⟨(R Z783 u32 32),(R Z5260 u109 109),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u98 Z1963 98),Z6713,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3534,Z7515,Z3534,Z3534⟩,Z4584⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4818 u76 76) u109 109),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5452,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2550 121),Z6890,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3835⟩,⟨⟨(R u7 Z337 7),Z4964,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5694,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),Z7076,(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2903 u52 52) u55 55) 56) u64 64)⟩,(R Z4123 u84 84)⟩,⟨⟨Z561,(R Z5143 u84 84),Z561,Z561⟩,⟨(R u98 Z1761 98),Z6118,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z3378,(R Z7311 u95 95),Z3378,Z3378⟩,Z4332⟩,⟨⟨Z859,(R Z5294 u112 112),Z859,Z859⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6738 u28 28),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3606,(R Z7578 u28 28),Z3606,Z3606⟩,(R Z4660 u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4855 u76 76),Z163,Z163⟩,⟨Z1128,(R Z5489 u112 112),Z1128,Z1128⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6923 u95 95),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3876⟩,⟨⟨(R u71 Z369 71),(R Z5034 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 Z1535 126),Z5748,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2963 121),Z7107,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z653,(R Z5181 u84 84),Z653,Z653⟩,⟨(R (R Z1839 u34 34) u52 52),Z6358,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3437,(R (R Z7393 u52 52) u108 108),Z3437,Z3437⟩,Z4403⟩,⟨⟨(R Z915 u90 90),(R (R Z5333 u90 90) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z2167 98),Z6772,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3675,(R Z7625 u52 52),Z3675,Z3675⟩,(R (R Z4744 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4774 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5376 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2313,Z6811,Z2313,Z2313⟩,⟨Z3759,(R (R Z7728 u52 52) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z263,(R Z4904 u84 84),Z263,Z263⟩,⟨Z1235,(R Z5560 u109 109),Z1235,Z1235⟩,⟨(R (R Z2715 u84 84) u120 120),Z6985,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4010 u76 76)⟩,⟨⟨Z453,(R (R (R Z5080 u84 84) u90 90) u109 109),Z453,Z453⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5833 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7204,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,(R Z4256 u90 90)⟩,⟨⟨Z703,Z5223,Z703,Z703⟩,⟨(R (R Z1923 u103 103) u109 109),Z6514,(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,⟨Z3509,(R Z7492 u95 95),Z3509,Z3509⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4797 u76 76) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R Z5408 u90 90),Z1070,Z1070⟩,⟨Z2507,(R Z6865 u108 108),Z2507,Z2507⟩,⟨Z3803,(R (R (R Z7792 u52 52) u95 95) u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z306 7),Z4935,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1352,Z5667,Z1352,Z1352⟩,⟨(R u126 Z2807 126),(R Z7043 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4060 u90 90)⟩,⟨⟨(R Z518 u43 43),(R Z5103 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u98 Z1749 98),(R Z5994 u95 95),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z3335,(R Z7285 u52 52),Z3335,Z3335⟩,(R Z4292 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5269 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1974,Z6718,Z1974,Z1974⟩,⟨Z3563,(R Z7524 u28 28),Z3563,Z3563⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨Z88,(R Z4824 u76 76),Z88,Z88⟩,⟨Z1106,Z5458,Z1106,Z1106⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),Z6895,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3854⟩,⟨⟨(R u7 Z341 7),Z4992,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R u57 Z2939 57),Z7084,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z599,(R (R Z5150 u84 84) u112 112),Z599,Z599⟩,⟨Z1765,(R Z6162 u52 52),Z1765,Z1765⟩,⟨Z3386,(R Z7328 u108 108),Z3386,Z3386⟩,(R Z4344 u112 112)⟩,⟨⟨Z875,Z5308,Z875,Z875⟩,⟨Z2083,Z6749,Z2083,Z2083⟩,⟨Z3613,(R (R Z7588 u28 28) u95 95),Z3613,Z3613⟩,Z4675⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4863 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5497,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2642,Z6932,Z2642,Z2642⟩,Z3881⟩,⟨⟨(R u1 Z389 1),Z5052,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1546 126),(R Z5768 u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5196 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1848 98),(R Z6386 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3446,Z7406,Z3446,Z3446⟩,Z4414⟩,⟨⟨Z938,(R Z5353 u90 90),Z938,Z938⟩,⟨(R u111 (R u107 Z2226 107) 111),(R Z6783 u28 28),(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3691,(R Z7639 u108 108),Z3691,Z3691⟩,(R (R Z4751 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4779 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1025,Z1025⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6816 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3764,(R (R Z7750 u28 28) u108 108),Z3764,Z3764⟩⟩,⟨⟨Z269,(R Z4909 u84 84),Z269,Z269⟩,⟨(R u57 Z1248 57),(R Z5570 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2719,(R (R Z6997 u28 28) u108 108),Z2719,Z2719⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨Z462,(R (R Z5084 u84 84) u90 90),Z462,Z462⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5845 u112 112),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u126 Z3206 126),Z7220,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u7 Z713 7),Z5248,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6586 u95 95) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3519,(R Z7502 u28 28),Z3519,Z3519⟩,(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4803 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R Z5423 u109 109),Z1075,Z1075⟩,⟨(R u57 Z2518 57),(R Z6876 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3823,(R Z7835 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z319 71),(R Z4946 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R Z5681 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2821 u120 120),Z7055,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4084⟩,⟨⟨Z547,(R (R Z5130 u84 84) u109 109),Z547,Z547⟩,⟨(R u98 Z1753 98),(R Z6014 u108 108),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z3353,(R Z7297 u28 28),Z3353,Z3353⟩,(R Z4299 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5273,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2030,(R Z6727 u108 108),Z2030,Z2030⟩,⟨Z3569,(R (R Z7529 u28 28) u52 52),Z3569,Z3569⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4842 u76 76) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z5467,Z1118,Z1118⟩,⟨Z2590,Z6901,Z2590,Z2590⟩,Z3862⟩,⟨⟨(R u71 Z361 71),Z5000,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5726 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2946 57),(R Z7091 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4146 u84 84)⟩,⟨⟨Z620,(R Z5155 u84 84),Z620,Z620⟩,⟨(R u107 Z1799 107),Z6266,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z3413,(R Z7355 u28 28),Z3413,Z3413⟩,Z4364⟩,⟨⟨Z885,(R (R Z5319 u90 90) u109 109),Z885,Z885⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3645,(R (R Z7593 u28 28) u108 108),Z3645,Z3645⟩,Z4704⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4877 u76 76) u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5525 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2649,(R Z6942 u108 108),Z2649,Z2649⟩,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5061 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1575 u32 32) u63 63),Z5774,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7154 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4196⟩,⟨⟨Z680,(R (R Z5201 u90 90) u112 112),Z680,Z680⟩,⟨(R u98 Z1857 98),(R Z6409 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3458,Z7416,Z3458,Z3458⟩,(R Z4486 u112 112)⟩,⟨⟨Z958,(R Z5358 u90 90),Z958,Z958⟩,⟨Z2253,Z6793,Z2253,Z2253⟩,⟨Z3712,(R (R Z7648 u28 28) u108 108),Z3712,Z3712⟩,(R (R Z4756 u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25561 ok25561)
