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
private def s26872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035953267949748324) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 125351036895284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966907031) (lf 6125039683181291503624) (lf 14966907031) (lf 14966907031)) (lf 3309863)) (node (node (lf 109960827576454) (lf 125351036928024) (lf 109960827576454) (lf 109960827576454)) (node (lf 3959840803) (lf 1008922871206674486) (lf 3959840803) (lf 3959840803)) (node (lf 53332689952801) (lf 828747003226963980) (lf 53332689952801) (lf 53332689952801)) (lf 3359067)) (node (node (lf 7674638256168252833928) (lf 981870486713974812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 6125039690877872898070) (lf 136355080077512) (lf 136355080077512)) (lf 136348770959367)) (node (node (lf 1279038238836817932) (lf 1026930672914726952) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14832738445) (lf 134702523793446) (lf 14832738445) (lf 14832738445)) (node (lf 2039929) (lf 747687704002871332) (lf 2039929) (lf 2039929)) (lf 9328607284))) (node (node (node (lf 1204359) (lf 1116978477548142616) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1035937872303685684) (lf 58827831877675) (lf 58827831877675)) (node (lf 12691792317210304249880) (lf 828753600028393480) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3375413)) (node (node (lf 80999653353768227677749252) (lf 981901273039798296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1548461) (lf 1117019159478976566) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 747674509863337996) (lf 6913040483) (lf 6913040483)) (lf 3391845)) (node (node (lf 46731190509587) (lf 8043735265026314502172) (lf 46731190509587) (lf 46731190509587)) (node (lf 1477229061658452038) (lf 9150639022727563657306) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 15906726117) (lf 999900282413105174) (lf 15906726117) (lf 15906726117)) (lf 116557561364504)) (node (node (lf 2214846487) (lf 1117012562409111592) (lf 2214846487) (lf 2214846487)) (node (lf 14966989007) (lf 16443572408) (lf 14966989007) (lf 14966989007)) (node (lf 1949918) (lf 936838888352776228) (lf 1949918) (lf 1949918)) (lf 116557292929078))) (node (node (node (lf 2483200005) (lf 94561892663320) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 1008926169741606964) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 999920078253801626) (lf 127555697967112) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522875)) (node (node (lf 7527046286980775231620) (lf 1117019159478976536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 5570617411) (lf 1117012562409111610) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132963) (lf 6125012668180596998164) (lf 130307766132963) (lf 130307766132963)) (lf 3309935)) (node (node (lf 116558702747780) (lf 1008900880973791272) (lf 116558702747780) (lf 116558702747780)) (node (lf 50032947060803) (lf 1103496267042521096) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407344877774) (lf 1044925283838492698) (lf 131407344877774) (lf 131407344877774)) (lf 954848892238331932)) (node (node (lf 1335331) (lf 900814488306368556) (lf 1335331) (lf 1335331)) (node (lf 123709085556937) (lf 6051162634893771505672) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 1044943976341749798) (lf 3326217) (lf 3326217)) (lf 954873081225707592))) (node (node (node (lf 1122439) (lf 128649974415384) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 119852807700534) (lf 3288719403) (lf 3288719403)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440973)) (node (node (lf 2214731785) (lf 7822194192156302082076) (lf 2214731785) (lf 2214731785)) (node (lf 13758963845) (lf 8634058121173113978952) (lf 13758963845) (lf 13758963845)) (node (lf 131407277777063) (lf 828753600833699860) (lf 131407277777063) (lf 131407277777063)) (lf 3473785)) (node (node (lf 50031738724379) (lf 109955995058216) (lf 50031738724379) (lf 50031738724379)) (node (lf 1679437) (lf 1103512760522489876) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 6493992592248802672672) (lf 2007251) (lf 2007251)) (lf 125353386082344)) (node (node (lf 55528357437477) (lf 8265096202707324796972) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728659) (lf 5903633718300100444168) (lf 1728659) (lf 1728659)) (node (lf 3277079) (lf 936845485422542896) (lf 3277079) (lf 3277079)) (lf 1026937272333533268)))) (node (node (node (node (lf 548869) (lf 1117021359777448042) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 109955995090996) (lf 126455045701766) (lf 126455045701766)) (node (lf 14899789974) (lf 7453205256490795139080) (lf 14899789974) (lf 14899789974)) (lf 3522857)) (node (node (lf 352267) (lf 918844280247222296) (lf 352267) (lf 352267)) (node (lf 1387172460461703188) (lf 1117009263874179126) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401457250336) (lf 6051252709085342334988) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539291)) (node (node (lf 1812127763) (lf 1053928081825644572) (lf 1812127763) (lf 1812127763)) (node (lf 127007083520195) (lf 8486511196778003169364) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098538) (lf 6272631657866327261206) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9328459800)) (node (node (lf 86322065875085) (lf 1035940071326973992) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436465227) (lf 134701315194918) (lf 5436465227) (lf 5436465227)) (node (lf 206716307144792) (lf 765702102512386084) (lf 206716307144792) (lf 206716307144792)) (lf 119856096297012))) (node (node (node (lf 1335435) (lf 3892641816) (lf 1335435) (lf 1335435)) (node (lf 129204227498147) (lf 981896874993221684) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232909840411) (lf 747672310840082440) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 86321394720901) (lf 1053958868151468056) (lf 86321394720901) (lf 86321394720901)) (node (lf 1548465) (lf 1008916274136809530) (lf 1548465) (lf 1548465)) (node (lf 15772459235) (lf 792710506137124876) (lf 15772459235) (lf 15772459235)) (lf 3539301)) (node (node (lf 46731190509573) (lf 8634031075386093895708) (lf 46731190509573) (lf 46731190509573)) (node (lf 13490512009) (lf 9150621013826612281444) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 936831191771381782) (lf 15906676909) (lf 15906676909)) (lf 123154631229464)) (node (node (lf 6375596055) (lf 1117018059967332392) (lf 6375596055) (lf 6375596055)) (node (lf 16040714443) (lf 1103496271471706186) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 7305703377987562766374) (lf 3252619) (lf 3252619)) (lf 123154362794038))) (node (node (node (lf 1122437) (lf 1026915279751708696) (lf 1122437) (lf 1122437)) (node (lf 130303739125901) (lf 1117012562409111604) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832853205) (lf 891787498916200456) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 85765531172892) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1859779) (lf 1117018059967332410) (lf 1859779) (lf 1859779)) (node (lf 15906709733) (lf 6051252713483388846100) (lf 15906709733) (lf 15906709733)) (lf 3457393)) (node (node (lf 10134634630) (lf 3624304680) (lf 10134634630) (lf 10134634630)) (node (lf 99740291179273090748661770) (lf 1103512759717183496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317522141232) (lf 1044926383350136858) (lf 202317522141232) (lf 202317522141232)) (lf 1116978478823964700)) (node (node (lf 11208532131) (lf 1116987273641377836) (lf 11208532131) (lf 11208532131)) (node (lf 8265082710607389065360) (lf 828739306377019400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162383) (lf 7453277332776530870314) (lf 3162383) (lf 3162383)) (lf 1035937874518523976))) (node (node (node (lf 1122313) (lf 112155286749208) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 918844280247222326) (lf 7449468971) (lf 7449468971)) (node (lf 15101321435) (lf 7674512144379207122956) (lf 15101321435) (lf 15101321435)) (lf 3211601)) (node (node (lf 5436088337) (lf 85765799706652) (lf 5436088337) (lf 5436088337)) (node (lf 15369674957) (lf 8634085142770878251080) (lf 15369674957) (lf 15369674957)) (node (lf 1071984270166999206) (lf 909828289731313684) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3219847)) (node (node (lf 120407060603027) (lf 123151745204264) (lf 120407060603027) (lf 120407060603027)) (node (lf 182524098199564) (lf 134702523744288) (lf 182524098199564) (lf 182524098199564)) (node (lf 1728691) (lf 828753601639006240) (lf 1728691) (lf 1728691)) (lf 128652189450280)) (node (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972369429) (lf 828744803935240200) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244315) (lf 936859785516154954) (lf 3244315) (lf 3244315)) (lf 1117009264881107028)))) (node (node (node (node (lf 548883) (lf 85765531074584) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 125351036928052) (lf 26940786647049) (lf 26940786647049)) (node (lf 53332287332377) (lf 6493992579054663139336) (lf 53332287332377) (lf 53332287332377)) (lf 3309867)) (node (node (lf 1400971) (lf 1026930672914726936) (lf 1400971) (lf 1400971)) (node (lf 1396180759362289702) (lf 1117012562409111606) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123710025113761) (lf 7453205258689818394636) (lf 123710025113761) (lf 123710025113761)) (lf 3277151)) (node (node (lf 14161191059) (lf 981870486714007580) (lf 14161191059) (lf 14161191059)) (node (lf 15503777987) (lf 9150611997831264501844) (lf 15503777987) (lf 15503777987)) (node (lf 131407411962059) (lf 7305658333195195957270) (lf 131407411962059) (lf 131407411962059)) (lf 9328558104)) (node (node (lf 121506840682637) (lf 1026937269984591912) (lf 121506840682637) (lf 121506840682637)) (node (lf 5302214727) (lf 134705745051690) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 792723700276658212) (lf 2007277) (lf 2007277)) (lf 125353654517812))) (node (node (node (lf 1597603) (lf 119852807553048) (lf 1597603) (lf 1597603)) (node (lf 128654337392778) (lf 1053954470104891444) (lf 128654337392778) (lf 128654337392778)) (node (lf 1558295504352788506) (lf 828759097586614280) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424567)) (node (node (lf 112711552868493) (lf 1035947767908483096) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450145) (lf 1117002666804314170) (lf 1450145) (lf 1450145)) (node (lf 15504007331) (lf 127555697999884) (lf 15504007331) (lf 15504007331)) (lf 3457383)) (node (node (lf 83418980732527781374738436) (lf 9150611967044938924060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15638077641) (lf 1103466580228128776) (lf 15638077641) (lf 15638077641)) (node (lf 7449960551) (lf 828750302701420570) (lf 7449960551) (lf 7449960551)) (lf 136348770959384)) (node (node (lf 87046200935750735069642768) (lf 900814488306352172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1712209) (lf 134705745363024) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023)) (lf 128651921014838))) (node (node (node (lf 11074183301) (lf 3892740120) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 1117015860944044084) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101305037) (lf 8781587002582412951560) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 1695883) (lf 981870486713860124) (lf 1695883) (lf 1695883)) (node (lf 14161633475) (lf 8043735289215570313288) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 7305631310497920057364) (lf 65428391780423) (lf 65428391780423)) (lf 3424627)) (node (node (lf 18143619768329) (lf 116553870114856) (lf 18143619768329) (lf 18143619768329)) (node (lf 129206509478091) (lf 1103496267310956556) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 909828290133966874) (lf 974947) (lf 974947)) (lf 9060139048)) (node (node (lf 11476983971) (lf 8043681230626878980140) (lf 11476983971) (lf 11476983971)) (node (lf 1008921229187940496) (lf 5682263782215928414216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293455) (lf 936849888971980842) (lf 3293455) (lf 3293455)) (lf 1026932874287022156))) (node (node (node (lf 79791760533807327459983364) (lf 125351036895256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703017) (lf 1026930672914726966) (lf 3288703017) (lf 3288703017)) (node (lf 15101321423) (lf 8781316788803793485836) (lf 15101321423) (lf 15101321423)) (lf 3391829)) (node (node (lf 11879456909) (lf 1008892084880834588) (lf 11879456909) (lf 11879456909)) (node (lf 1026937276964864194) (lf 9150639012831959007304) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 136904835916005) (lf 7674737328758622568468) (lf 136904835916005) (lf 136904835916005)) (lf 3441021)) (node (node (lf 119857170497674) (lf 109955995090984) (lf 119857170497674) (lf 119857170497674)) (node (lf 14832738507) (lf 1103490771363348516) (lf 14832738507) (lf 14832738507)) (node (lf 958549) (lf 891813892027105312) (lf 958549) (lf 958549)) (lf 94567328563244)) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531287650886656020) (lf 1044917586049024008) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3178785) (lf 127557308973136) (lf 3178785) (lf 3178785)) (lf 1053962168901124186)))) (node (node (node (node (lf 1138821) (lf 1008892084880637976) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 954873077803057204) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 7674584199774221926408) (lf 66526963769417) (lf 66526963769417)) (lf 3178801)) (node (node (lf 42334217707533) (lf 1008918473160097816) (lf 42334217707533) (lf 42334217707533)) (node (lf 2031801) (lf 1117015860944044086) (lf 2031801) (lf 2031801)) (node (lf 1013431976714698912) (lf 7674584201973245181964) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440993)) (node (node (lf 12013756563) (lf 8265042150715703230492) (lf 12013756563) (lf 12013756563)) (node (lf 48933703852103) (lf 9150593986731289870426) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690218) (lf 792716003695263766) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9328607256)) (node (node (lf 8117414157133615939724) (lf 1008926169741606952) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7449731143) (lf 134701986283568) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 936849888569327652) (lf 1941693) (lf 1941693)) (lf 136348770959412))) (node (node (node (lf 1409359877) (lf 128649974317080) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1026937269984591924) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066907) (lf 891813890416492552) (lf 122610245066907) (lf 122610245066907)) (lf 3391803)) (node (node (lf 6346382602072256233604) (lf 1117015860944044056) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416589985) (lf 1117004865827602490) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 6124994653782087483412) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 954848892909928580) (lf 94561624227880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1044949476249747592) (lf 1103478674856214536) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503516619794991923246) (lf 6125057707475405668378) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85771235524636)) (node (node (lf 123705863938193) (lf 1008900880973856812) (lf 123705863938193) (lf 123705863938193)) (node (lf 6510223433) (lf 5460866824533992112136) (lf 6510223433) (lf 6510223433)) (node (lf 3211529) (lf 127555698212902) (lf 3211529) (lf 3211529)) (lf 119856096297018))) (node (node (node (lf 73735) (lf 119852807651352) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 1117019159478976564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832738461) (lf 5903624713299868942348) (lf 14832738461) (lf 14832738461)) (lf 3244363)) (node (node (lf 1140957193) (lf 1116978477548240924) (lf 1140957193) (lf 1140957193)) (node (lf 14295867587) (lf 9150539933640156676168) (lf 14295867587) (lf 14295867587)) (node (lf 13208400242012120989734) (lf 6493992585651732906004) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375481)) (node (node (lf 48930482233365) (lf 126450682724392) (lf 48930482233365) (lf 48930482233365)) (node (lf 8634004080183119200394) (lf 1103478675661520916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 127555698114586) (lf 811059) (lf 811059)) (lf 116557292929064)) (node (node (lf 15235113123) (lf 9150485875051465343020) (lf 15235113123) (lf 15235113123)) (node (lf 14698586323) (lf 6493920521460625080328) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 127555698294832) (lf 3227925) (lf 3227925)) (lf 981901276059746388))) (node (node (node (lf 79174032212100) (lf 112155286781976) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 954875276826345526) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 6493929530858903093260) (lf 1827023) (lf 1827023)) (lf 3539285)) (node (node (lf 14026940553) (lf 1116978477548339228) (lf 14026940553) (lf 14026940553)) (node (lf 1026937276964814980) (lf 9150539935839179931724) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1117020816129425608) (lf 1071938082557329428) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3383707)) (node (node (lf 15944730714125) (lf 136347495383080) (lf 15944730714125) (lf 15944730714125)) (node (lf 14832771277) (lf 1103512761596231716) (lf 14832771277) (lf 14832771277)) (node (lf 2007253) (lf 891800693055733792) (lf 2007253) (lf 2007253)) (lf 981879286095626284)) (node (node (lf 1368103) (lf 112155286749236) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364884) (lf 6493947543058389352456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3309861) (lf 936857580050448454) (lf 3309861) (lf 3309861)) (lf 1053965467167572064))))) (node (node (node (node (node (lf 90117) (lf 1117018061242564708) (lf 90117) (lf 90117)) (node (lf 11208507526) (lf 126450682740788) (lf 11208507526) (lf 11208507526)) (node (lf 14899888326) (lf 6493974564656153624584) (lf 14899888326) (lf 14899888326)) (lf 3326247)) (node (node (lf 1138699) (lf 126450682773528) (lf 1138699) (lf 1138699)) (node (lf 3959840787) (lf 1026937269984591926) (lf 3959840787) (lf 3959840787)) (node (lf 53332287299617) (lf 7305604284502109274124) (lf 53332287299617) (lf 53332287299617)) (lf 3440987)) (node (node (lf 1204243) (lf 1008892084880850972) (lf 1204243) (lf 1204243)) (node (lf 12027736546106405347334) (lf 9150639015030982262860) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 828750302432985110) (lf 1925227) (lf 1925227)) (lf 85770966892568)) (node (node (lf 88521223397525) (lf 1117002666804314152) (lf 88521223397525) (lf 88521223397525)) (node (lf 15906480269) (lf 1103490771497566246) (lf 15906480269) (lf 15906480269)) (node (lf 1693419988264583256) (lf 1044926384021225508) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 112159514787892))) (node (node (node (lf 1335431) (lf 94560953106456) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 1053952271081603124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12691900403601361141784) (lf 7305658325498614562824) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3391797)) (node (node (lf 81000833945388945089052676) (lf 1008922871206674456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548445) (lf 1117021358502264886) (lf 1548445) (lf 1548445)) (node (lf 7181475939) (lf 7453250294686092181516) (lf 7181475939) (lf 7181475939)) (lf 3424613)) (node (node (lf 29139004497941) (lf 8265096193911231774748) (lf 29139004497941) (lf 29139004497941)) (node (lf 1477229061658451976) (lf 8486529217773582450784) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15906726093) (lf 7674737329858134196246) (lf 15906726093) (lf 15906726093)) (lf 119855827861528)) (node (node (lf 6375612447) (lf 1026943867054456872) (lf 6375612447) (lf 6375612447)) (node (lf 16040730831) (lf 1103496271203270726) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 1044949473765752868) (lf 3187075) (lf 3187075)) (lf 116557561364534))) (node (node (node (lf 9463472261) (lf 900814488306286616) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 1026940568519524404) (lf 97318390292645) (lf 97318390292645)) (node (lf 990912328639266970) (lf 1071957875511640072) (lf 990912328639266970) (lf 990912328639266970)) (lf 3350935)) (node (node (lf 253969) (lf 1117021358502264856) (lf 253969) (lf 253969)) (node (lf 1630403) (lf 1026943867054456890) (lf 1630403) (lf 1630403)) (node (lf 15638241507) (lf 828747003763834900) (lf 15638241507) (lf 15638241507)) (lf 3375473)) (node (node (lf 1237015) (lf 1026915279751708712) (lf 1237015) (lf 1237015)) (node (lf 58829979623499) (lf 74774643146760) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449747505) (lf 828753601236353050) (lf 7449747505) (lf 7449747505)) (lf 981870490002604060)) (node (node (lf 2617548835) (lf 954857684640120876) (lf 2617548835) (lf 2617548835)) (node (lf 123709085556881) (lf 6124949611188743929864) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 909818390100131878) (lf 3195149) (lf 3195149)) (lf 1008916274136809479))) (node (node (node (lf 1237127) (lf 136347495333912) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 123151745237046) (lf 3288719399) (lf 3288719399)) (node (lf 12913153249393756454942) (lf 828743704692031500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457357)) (node (node (lf 3288473609) (lf 8412490002516081475612) (lf 3288473609) (lf 3288473609)) (node (lf 15369674953) (lf 9150566955237920948296) (lf 15369674953) (lf 15369674953)) (node (lf 128108608413863) (lf 7674593213570546450452) (lf 128108608413863) (lf 128108608413863)) (lf 3506553)) (node (node (lf 50031738740763) (lf 112155286749224) (lf 50031738740763) (lf 50031738740763)) (node (lf 44535388921869) (lf 765696606900404250) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 7674584212968361459744) (lf 2007219) (lf 2007219)) (lf 125353654517800)) (node (node (lf 55528894308389) (lf 8412670155297269645356) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698569923) (lf 6051207670890045292552) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 936857586492899398) (lf 3326231) (lf 3326231)) (lf 1026937272601968724)))) (node (node (node (node (lf 286731) (lf 85764591550488) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 112155286782004) (lf 26940786663461) (lf 26940786663461)) (node (lf 122059885166742) (lf 720650713075810312) (lf 122059885166742) (lf 122059885166742)) (lf 3162411)) (node (node (lf 614411) (lf 954873077803057176) (lf 614411) (lf 614411)) (node (lf 11363716796102272647188) (lf 1008926169741606966) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401054597152) (lf 6125039685380314759180) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162463)) (node (node (lf 10134659219) (lf 1116978477548355612) (lf 10134659219) (lf 10134659219)) (node (lf 13893181639) (lf 8634085149367948017748) (lf 13893181639) (lf 13893181639)) (node (lf 1630363545428901930) (lf 6493992586751244533782) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94567060045848)) (node (node (lf 121506572230797) (lf 1117004865827602472) (lf 121506572230797) (lf 121506572230797)) (node (lf 5436465223) (lf 134705745018918) (lf 5436465223) (lf 5436465223)) (node (lf 16712106216) (lf 828759099465662500) (lf 16712106216) (lf 16712106216)) (lf 123154362794036))) (node (node (node (lf 1597579) (lf 109955994943512) (lf 1597579) (lf 1597579)) (node (lf 94569476931722) (lf 1008918473160097844) (lf 94569476931722) (lf 94569476931722)) (node (lf 1558297154224275530) (lf 1044926382142177288) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522869)) (node (node (lf 95117487743109) (lf 1117009263874179096) (lf 95117487743109) (lf 95117487743109)) (node (lf 1548449) (lf 1026930672914726970) (lf 1548449) (lf 1548449)) (node (lf 15369789635) (lf 891813890684928012) (lf 15369789635) (lf 15369789635)) (lf 3359079)) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 128107132035271) (lf 9150639028225121796196) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906480301) (lf 999881586957287446) (lf 15906480301) (lf 15906480301)) (lf 125353386082328)) (node (node (lf 1318945) (lf 1117019159478976552) (lf 1318945) (lf 1318945)) (node (lf 14966972615) (lf 134705745313866) (lf 14966972615) (lf 14966972615)) (node (lf 3260675) (lf 792724799788285990) (lf 3260675) (lf 3260675)) (lf 123154631229494))) (node (node (node (lf 10000375941) (lf 1035922479140667416) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 1026943867054456884) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832853197) (lf 909801897425715208) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 1187979) (lf 900805692213231644) (lf 1187979) (lf 1187979)) (node (lf 13624729795) (lf 1117021358502264890) (lf 13624729795) (lf 13624729795)) (node (lf 15638241445) (lf 6125039689778361270292) (lf 15638241445) (lf 15638241445)) (lf 3482023)) (node (node (lf 18143619768341) (lf 3892740136) (lf 18143619768341) (lf 18143619768341)) (node (lf 99740291233317385855918090) (lf 666609718516678668) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 24696717360) (lf 828755800259641370) (lf 24696717360) (lf 24696717360)) (lf 94567060045864)) (node (node (lf 11476967587) (lf 900814488306401324) (lf 11476967587) (lf 11476967587)) (node (lf 941365585509941392) (lf 7305541231908302716936) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 7674638261661448142890) (lf 3211535) (lf 3211535)) (lf 1053952273296474184))) (node (node (node (lf 40134926016521) (lf 116553870131224) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 954873077803057206) (lf 7449468967) (lf 7449468967)) (node (lf 15101321435) (lf 666609716570521612) (lf 15101321435) (lf 15101321435)) (lf 3244369)) (node (node (lf 5436219409) (lf 900805692213329948) (lf 5436219409) (lf 5436219409)) (node (lf 14295867525) (lf 9150593976835685220424) (lf 14295867525) (lf 14295867525)) (node (lf 1044962122311188646) (lf 936849887495585812) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3375485)) (node (node (lf 85772310036618) (lf 125351036895272) (lf 85772310036618) (lf 85772310036618)) (node (lf 182524299550732) (lf 1103473179177041956) (lf 182524299550732) (lf 182524299550732)) (node (lf 134155586912434) (lf 7305658338692754096160) (lf 134155586912434) (lf 134155586912434)) (lf 136348502523944)) (node (node (lf 125905692565637) (lf 9150566939844758159404) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531287650886656082) (lf 7305586267904576503816) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 3440925) (lf 111063023157322) (lf 3440925) (lf 3440925)) (lf 1117009265149542484)))) (node (node (node (node (lf 548899) (lf 85765799510040) (lf 548899) (lf 548899)) (node (lf 1333091880732508196) (lf 128649974464564) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 66526426865737) (lf 828752500516749320) (lf 66526426865737) (lf 66526426865737)) (lf 3440941)) (node (node (lf 1663115) (lf 1035937872303685656) (lf 1663115) (lf 1663115)) (node (lf 1396180759362289686) (lf 1026943867054456886) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123709890896033) (lf 720652912099065868) (lf 123709890896033) (lf 123709890896033)) (lf 3318163)) (node (node (lf 10403111059) (lf 1116978477548388380) (lf 10403111059) (lf 10403111059)) (node (lf 15503843527) (lf 9150621005030519259220) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962027) (lf 747680007421476886) (lf 131407411962027) (lf 131407411962027)) (lf 9060139032)) (node (node (lf 6936696433977169445004) (lf 1035944469373550632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6375989323) (lf 1103490772168654896) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 1044931881579446308) (lf 2007261) (lf 2007261)) (lf 126453166161972))) (node (node (node (lf 7158066364012550996100) (lf 123151745089560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1117004865827602484) (lf 1417261) (lf 1417261)) (node (lf 122610379350219) (lf 7305703361494888349704) (lf 122610379350219) (lf 122610379350219)) (lf 3473719)) (node (node (lf 95118293049477) (lf 1117012562409111576) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685090993) (lf 981896874993221690) (lf 12685090993) (lf 12685090993)) (node (lf 15772442819) (lf 7674737324360576057356) (lf 15772442819) (lf 15772442819)) (lf 3539303)) (node (node (lf 117108525670547) (lf 9150620974244193681436) (lf 117108525670547) (lf 117108525670547)) (node (lf 14027399305) (lf 1103469878763061256) (lf 14027399305) (lf 14027399305)) (node (lf 7449960495) (lf 7305631313796454940698) (lf 7449960495) (lf 7449960495)) (lf 85770966990876)) (node (node (lf 10625756950164884652048) (lf 918828887084269612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 53331750395977) (lf 1103512764549021776) (lf 53331750395977) (lf 53331750395977)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795)) (lf 128652189450294))) (node (node (node (lf 1220741) (lf 109955995041816) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 1053967664244621364) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101304989) (lf 127552476348424) (lf 15101304989) (lf 15101304989)) (lf 3408201)) (node (node (lf 1695879) (lf 1008892084880736284) (lf 1695879) (lf 1695879)) (node (lf 15235375299) (lf 8265096218100487585864) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7453205263087864905748) (lf 61029808136231) (lf 61029808136231)) (lf 3473779)) (node (node (lf 48930482233367) (lf 119852807651368) (lf 48930482233367) (lf 48930482233367)) (node (lf 129207314784459) (lf 134705744805900) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 936849887898239002) (lf 974931) (lf 974931)) (lf 109960223064104)) (node (node (lf 12013854883) (lf 8265042159511796252716) (lf 12013854883) (lf 12013854883)) (node (lf 1728595) (lf 5903624711100845686792) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 127555698245674) (lf 3326223) (lf 3326223)) (lf 1026932874555457612))) (node (node (node (lf 79791760605864921497911300) (lf 128649974431768) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 1035937872303685686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967070927) (lf 5682272791614206427148) (lf 14967070927) (lf 14967070927)) (lf 3424597)) (node (node (lf 14026940557) (lf 1026906483658752028) (lf 14026940557) (lf 14026940557)) (node (lf 954875284611940484) (lf 8043735291414593568844) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 128108608659657) (lf 891794095985967124) (lf 128108608659657) (lf 128108608659657)) (lf 3473789)) (node (node (lf 1286173) (lf 116553870164008) (lf 1286173) (lf 1286173)) (node (lf 15906480331) (lf 1103496268921569316) (lf 15906480331) (lf 15906480331)) (node (lf 958517) (lf 936849888300892192) (lf 958517) (lf 958517)) (lf 900814492802809900)) (node (node (lf 125355399856260) (lf 9150620983040286703660) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832804051) (lf 5903651732698609958920) (lf 14832804051) (lf 14832804051)) (node (lf 3211553) (lf 15570763864) (lf 3211553) (lf 3211553)) (lf 1117012563684425818)))) (node (node (node (node (lf 1204357) (lf 1026906483658555416) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 981894675969933364) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332287234073) (lf 738665111585325064) (lf 53332287234073) (lf 53332287234073)) (lf 3211569)) (node (node (lf 24740957888517) (lf 1026932871938015256) (lf 24740957888517) (lf 24740957888517)) (node (lf 172627285393450) (lf 1035953265466703926) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709957996704) (lf 738667310608580620) (lf 123709957996704) (lf 123709957996704)) (lf 3490145)) (node (node (lf 14161240211) (lf 8412616103305648078876) (lf 14161240211) (lf 14161240211)) (node (lf 44535120453641) (lf 8486529214475047567450) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 891813891356016662) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 109960223064088)) (node (node (lf 8117414155484147122316) (lf 1026940568519524392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7449862223) (lf 134705745100848) (lf 7449862223) (lf 7449862223)) (node (lf 1810621) (lf 101166076330020) (lf 1810621) (lf 1810621)) (lf 9328607286))) (node (node (node (lf 2483101701) (lf 136347495235608) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1035944469373550644) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 909828288926007304) (lf 122610245001371) (lf 122610245001371)) (lf 3440955)) (node (node (lf 7526974222789667537028) (lf 1035953265466703896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103366442483872) (lf 981901273039798330) (lf 103366442483872) (lf 103366442483872)) (node (lf 195720855199842) (lf 828744804740546580) (lf 195720855199842) (lf 195720855199842)) (lf 3457387)) (node (node (lf 116558702747794) (lf 918828887084204072) (lf 116558702747794) (lf 116558702747794)) (node (lf 1663051) (lf 134702523547656) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 6493992588950267789338) (lf 16040943847) (lf 16040943847)) (lf 85771235541020)) (node (node (lf 15100813469) (lf 1026915279751774252) (lf 15100813469) (lf 15100813469)) (node (lf 101553310987325458780586000) (lf 5534653800828964536328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913)) (lf 123154362794042))) (node (node (node (lf 188423) (lf 123151745187864) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1117021358502264884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8265136760400524181660) (lf 6051198665889813790732) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342667)) (node (node (lf 2214731789) (lf 774704901304713244) (lf 2214731789) (lf 2214731789)) (node (lf 15369674947) (lf 8265123239698251857992) (lf 15369674947) (lf 15369674947)) (node (lf 131407277777123) (lf 7674584206371291693076) (lf 131407277777123) (lf 131407277777123)) (lf 3408249)) (node (node (lf 48929945329673) (lf 128649974415400) (lf 48929945329673) (lf 48929945329673)) (node (lf 8634058124478226456714) (lf 1103490770289606676) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 7453376403172240179226) (lf 679987) (lf 679987)) (lf 116557561364520)) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 828743704423596040) (lf 14295916691) (lf 14295916691)) (node (lf 3162391) (lf 1071957878195994672) (lf 3162391) (lf 3162391)) (lf 981901276328181844))) (node (node (node (lf 900799099506311300) (lf 116553870163992) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 1008918473160097846) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (lf 3178841)) (node (node (lf 11879587985) (lf 900805692213346332) (lf 11879587985) (lf 11879587985)) (node (lf 1026937276964864132) (lf 9150566957436944203852) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 136355080093924) (lf 6272586621870053474326) (lf 136355080093924) (lf 136355080093924)) (lf 9059893259)) (node (node (lf 18143888187405) (lf 954873077803057192) (lf 18143888187405) (lf 18143888187405)) (node (lf 15906513101) (lf 1103475378334548006) (lf 15906513101) (lf 15906513101)) (node (lf 8121147495) (lf 6494001601647080685604) (lf 8121147495) (lf 8121147495)) (lf 1008900883859898412)) (node (node (lf 56628540153895) (lf 116553870131252) (lf 56628540153895) (lf 56628540153895)) (node (lf 14967005383) (lf 828747002958528520) (lf 14967005383) (lf 14967005383)) (node (lf 3162407) (lf 1044949476047454278) (lf 3162407) (lf 3162407)) (lf 1053965467436007520))))) (node (node (node (node (node (lf 155653) (lf 1053968765970890854) (lf 155653) (lf 155653)) (node (lf 126455045701766) (lf 128649974431796) (lf 126455045701766) (lf 126455045701766)) (node (lf 14899888278) (lf 828750301493461000) (lf 14899888278) (lf 14899888278)) (lf 3408169)) (node (node (lf 106507) (lf 128649974464536) (lf 106507) (lf 106507)) (node (lf 12013813906) (lf 1035944469373550646) (lf 12013813906) (lf 12013813906)) (node (lf 1585320401457315920) (lf 7453178237092054122508) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473755)) (node (node (lf 1543675923) (lf 1026906483658768412) (lf 1543675923) (lf 1543675923)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 7305631311597431685142) (lf 61030076604459) (lf 61030076604459)) (lf 85771235328024)) (node (node (lf 88521223397517) (lf 954875276826345512) (lf 88521223397517) (lf 88521223397517)) (node (lf 8707854109071898132620) (lf 1103492970520854566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 206716307161204) (lf 828755800930730020) (lf 206716307161204) (lf 206716307161204)) (lf 116557292929076))) (node (node (node (lf 1597575) (lf 3489988632) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 1117002666804314164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691900407449987383320) (lf 7453232278088559411208) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3424565)) (node (node (lf 81000834017446539126980612) (lf 1026937269984591896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992669) (lf 954873077803057210) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 765688908372852748) (lf 7181492323) (lf 7181492323)) (lf 3457381)) (node (node (lf 46731190542357) (lf 8412670146501176623132) (lf 46731190542357) (lf 46731190542357)) (node (lf 14027399367) (lf 9150621011627589025888) (lf 14027399367) (lf 14027399367)) (node (lf 15906726061) (lf 891795195497594902) (lf 15906726061) (lf 15906726061)) (lf 119856096296984)) (node (node (lf 2080595991) (lf 1053965465221333032) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 134705745281094) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139)) (lf 119855827861558))) (node (node (node (lf 10000343173) (lf 954857684640038936) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 1035947767908483124) (lf 97318390292621) (lf 97318390292621)) (node (lf 999919527894007962) (lf 7453376393276635529224) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 647185) (lf 774704900767809564) (lf 647185) (lf 647185)) (node (lf 1663171) (lf 1035951066443415610) (lf 1663171) (lf 1663171)) (node (lf 128108474425509) (lf 7453178241490100633620) (lf 128108474425509) (lf 128108474425509)) (lf 3408241)) (node (node (lf 84022336846697872777953286) (lf 1035922479140667432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 58829979607107) (lf 134699301928968) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696963152) (lf 7305658335394219212826) (lf 24696963152) (lf 24696963152)) (lf 1008892087498440732)) (node (node (lf 2885984291) (lf 1008900880973873196) (lf 2885984291) (lf 2885984291)) (node (lf 123709085524113) (lf 6272523563778688778248) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 936839987864404006) (lf 3244301) (lf 3244301)) (lf 1008916276754251848))) (node (node (node (lf 1368199) (lf 3892756504) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 125351036928054) (lf 7449485359) (lf 7449485359)) (node (lf 1576312652513787934) (lf 7305577262904345001996) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3490125)) (node (node (lf 5435957257) (lf 9150359765465805717532) (lf 5435957257) (lf 5435957257)) (node (lf 14295834757) (lf 8412724213885960978504) (lf 14295834757) (lf 14295834757)) (node (lf 131407143297191) (lf 747678907909849108) (lf 131407143297191) (lf 131407143297191)) (lf 3539321)) (node (node (lf 50031738707987) (lf 116553870131240) (lf 50031738707987) (lf 50031738707987)) (node (lf 182524299550794) (lf 1103490770692259866) (lf 182524299550794) (lf 182524299550794)) (node (lf 1859795) (lf 738678305724858400) (lf 1859795) (lf 1859795)) (lf 126452897726504)) (node (node (lf 55528894341157) (lf 8486457131592242069548) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 108863999901766) (lf 3162395) (lf 3162395)) (lf 1035944471588290644)))) (node (node (node (node (lf 548875) (lf 774704900767711256) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 116553870164020) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332287332425) (lf 6125057697579801018376) (lf 53332287332425) (lf 53332287332425)) (lf 3195179)) (node (node (lf 1155211) (lf 981894675969933336) (lf 1155211) (lf 1155211)) (node (lf 1387172460461588500) (lf 1026940568519524406) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025212113) (lf 828750301761896460) (lf 123710025212113) (lf 123710025212113)) (lf 3211615)) (node (node (lf 10403094675) (lf 900805692213379100) (lf 10403094675) (lf 10403094675)) (node (lf 127007486189767) (lf 9150593983432754987092) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630361895557480490) (lf 738672808166719510) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567328481304)) (node (node (lf 88521223348365) (lf 981901273039798312) (lf 88521223348365) (lf 88521223348365)) (node (lf 6376005711) (lf 1103512761730449446) (lf 6376005711) (lf 6376005711)) (node (lf 16712106168) (lf 7305703376888051138596) (lf 16712106168) (lf 16712106168)) (lf 123154631229492))) (node (node (node (lf 1335443) (lf 112155286634520) (lf 1335443) (lf 1335443)) (node (lf 128654404575370) (lf 1026932871938015284) (lf 128654404575370) (lf 128654404575370)) (node (lf 1558297154224275482) (lf 6494019600652427411464) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359031)) (node (node (lf 95118293082253) (lf 1008926169741606936) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515697) (lf 1035937872303685690) (lf 1515697) (lf 1515697)) (node (lf 15369789603) (lf 936849886958714892) (lf 15369789603) (lf 15369789603)) (lf 3408231)) (node (node (lf 46732801122309) (lf 9150566931048665137180) (lf 46732801122309) (lf 46732801122309)) (node (lf 114912455614601) (lf 1103463281693196296) (lf 114912455614601) (lf 114912455614601)) (node (lf 1067481769849749676) (lf 6051252716781923729434) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 126452897726488)) (node (node (lf 53328528777241) (lf 1117021358502264872) (lf 53328528777241) (lf 53328528777241)) (node (lf 16040714439) (lf 1103512764146368586) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 1044931881713664038) (lf 3318163) (lf 3318163)) (lf 125353654517814))) (node (node (node (lf 11074117765) (lf 1116987273641295896) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1035951066443415604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832853149) (lf 936823495189987336) (lf 14832853149) (lf 14832853149)) (lf 3260743)) (node (node (lf 1187975) (lf 918820090991149084) (lf 1187975) (lf 1187975)) (node (lf 14161600707) (lf 8486421118188385828936) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 6493974571253223391252) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506545)) (node (node (lf 13745439023113) (lf 109955995041832) (lf 13745439023113) (lf 13745439023113)) (node (lf 99740291233317385788735498) (lf 1103463281961631756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 7305703371390492999706) (lf 958563) (lf 958563)) (lf 9060122664)) (node (node (lf 12013838499) (lf 1116987273641410604) (lf 12013838499) (lf 12013838499)) (node (lf 1008921229322190992) (lf 630578720528236552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 792726998811541546) (lf 3244303) (lf 3244303)) (lf 1117002668079775816))) (node (node (node (lf 40134926082057) (lf 119852807667736) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 981894675969933366) (lf 1450033) (lf 1450033)) (node (lf 15101321423) (lf 8191020978444014092300) (lf 15101321423) (lf 15101321423)) (lf 3260753)) (node (node (lf 9731940489) (lf 954848888547082268) (lf 9731940489) (lf 9731940489)) (node (lf 15369609349) (lf 8634103157169387765832) (lf 15369609349) (lf 15369609349)) (node (lf 1071984270166769830) (lf 101165002588180) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3391869)) (node (node (lf 981870491076804746) (lf 126450682740776) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14027432139) (lf 1103478676735262756) (lf 14027432139) (lf 14027432139)) (node (lf 991349) (lf 747685504979615776) (lf 991349) (lf 991349)) (lf 136348770959400)) (node (node (lf 94569074278532) (lf 8412724198492798189612) (lf 94569074278532) (lf 94569074278532)) (node (lf 12544308436063486623764) (lf 7674521149379438624776) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490077) (lf 127556906319946) (lf 3490077) (lf 3490077)) (lf 1008926172627337306)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805692213133336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 136347495383092) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933972287513) (lf 7305649318299359805448) (lf 48933972287513) (lf 48933972287513)) (lf 3457325)) (node (node (lf 1155085) (lf 1053952271081603096) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 1035951066443415606) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709958095056) (lf 6493992581253686394892) (lf 123709958095056) (lf 123709958095056)) (lf 3342687)) (node (node (lf 12013723795) (lf 7822320292945868685340) (lf 12013723795) (lf 12013723795)) (node (lf 8486430125394151096454) (lf 9150639019429028773972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 6494019608349008805910) (lf 131407411765419) (lf 131407411765419)) (lf 9328574488)) (node (node (lf 8117288054694580748428) (lf 1053958868151468072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7449731147) (lf 1103492971191943216) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 891813892295540772) (lf 2007229) (lf 2007229)) (lf 128651921014836))) (node (node (node (lf 1089541) (lf 125351036780568) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 981901273039798324) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733373595) (lf 792708307113869320) (lf 121510733373595) (lf 121510733373595)) (lf 3522871)) (node (node (lf 112710479093893) (lf 1026943867054456856) (lf 112710479093893) (lf 112710479093893)) (node (lf 12685090977) (lf 1008918473160097850) (lf 12685090977) (lf 12685090977)) (node (lf 15772442787) (lf 5682272796012252938260) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 117108525670533) (lf 9150638988642703196188) (lf 117108525670533) (lf 117108525670533)) (node (lf 15638012041) (lf 1103472077786349576) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 7453205266386399789082) (lf 7449927727) (lf 7449927727)) (lf 85771235426332)) (node (node (lf 10625756950164884619280) (lf 954857684640104492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436448841) (lf 16443572312) (lf 5436448841) (lf 5436448841)) (node (lf 3547567) (lf 101166210547750) (lf 3547567) (lf 3547567)) (lf 136348770959414))) (node (node (node (lf 1351813) (lf 112155286732824) (lf 1351813) (lf 1351813)) (node (lf 6936768500368374268044) (lf 1117018059967332404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832804045) (lf 5534689831825006821388) (lf 14832804045) (lf 14832804045)) (lf 3490121)) (node (node (lf 113259362467974) (lf 1026906483658653724) (lf 113259362467974) (lf 113259362467974)) (node (lf 14295834819) (lf 8412670170690432434248) (lf 14295834819) (lf 14295834819)) (node (lf 13208400242012121219110) (lf 720657310145576980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506547)) (node (node (lf 48929945346057) (lf 123151745187880) (lf 48929945346057) (lf 48929945346057)) (node (lf 129207314768067) (lf 1103472078591655956) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 101165405241370) (lf 974899) (lf 974899)) (lf 109960491499560)) (node (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 6051198663690790535176) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 936842186887659562) (lf 3178773) (lf 3178773)) (lf 1053954472319729740))) (node (node (node (lf 79791760605869319544422404) (lf 136347495350296) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686289) (lf 1053952271081603126) (lf 11879686289) (lf 11879686289)) (node (lf 1827035) (lf 6051207673089068548108) (lf 1827035) (lf 1827035)) (lf 3473749)) (node (node (lf 10805715081) (lf 1035913683047710748) (lf 10805715081) (lf 10805715081)) (node (lf 1026932878649868420) (lf 8265096220299510841420) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 136904835915977) (lf 936830092259754004) (lf 136904835915977) (lf 136904835915977)) (lf 3506557)) (node (node (lf 18143888236565) (lf 123151745237032) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758980237) (lf 134701180977188) (lf 13758980237) (lf 13758980237)) (node (lf 2040053) (lf 101165807894560) (lf 2040053) (lf 2040053)) (lf 918828891312324652)) (node (node (lf 1026915284114751620) (lf 9150638997438796218412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916693) (lf 6051225685288554807304) (lf 14295916693) (lf 14295916693)) (node (lf 3244321) (lf 127558248497246) (lf 3244321) (lf 3244321)) (lf 1026943869403299936)))) (node (node (node (node (lf 1335429) (lf 1035913683047514136) (lf 1335429) (lf 1335429)) (node (lf 32438613270563) (lf 1008916274136809524) (lf 32438613270563) (lf 32438613270563)) (node (lf 66526963769369) (lf 1044925282630533128) (lf 66526963769369) (lf 66526963769369)) (lf 3244337)) (node (node (lf 42334217674757) (lf 1035940071326973976) (lf 42334217674757) (lf 42334217674757)) (node (lf 172627285393434) (lf 1117018059967332406) (lf 172627285393434) (lf 172627285393434)) (node (lf 123709823778976) (lf 828753600296828940) (lf 123709823778976) (lf 123709823778976)) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 9150485866255372320796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964745) (lf 9150612001129799385178) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062978719843958954) (lf 936849887629803542) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 109960491499544)) (node (node (lf 8117414157133615890572) (lf 1035947767908483112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14027448523) (lf 1103512762401538096) (lf 14027448523) (lf 14027448523)) (node (lf 134156258083004) (lf 127555698196516) (lf 134156258083004) (lf 134156258083004)) (lf 109960223064118))) (node (node (node (lf 1409392645) (lf 94561490010136) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 1053958868151468084) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 999920078253867210) (lf 936849886690279432) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473723)) (node (node (lf 7527046280383705464964) (lf 1053967664244621336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1597507) (lf 1117009263874179130) (lf 1597507) (lf 1597507)) (node (lf 1603345245797105700) (lf 675621313871790100) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3539307)) (node (node (lf 116558232961156) (lf 954857684640038952) (lf 116558232961156) (lf 116558232961156)) (node (lf 50033081294923) (lf 1103490769484300296) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 828752501724708890) (lf 16040943823) (lf 16040943823)) (lf 85771235573788)) (node (node (lf 15100813457) (lf 1053936877918650412) (lf 15100813457) (lf 15100813457)) (node (lf 123709085573325) (lf 5682227753418909384712) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260681) (lf 7674737338654227218470) (lf 3260681) (lf 3260681)) (lf 123154631229498))) (node (node (node (lf 319495) (lf 125351036878872) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 109955995090998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (lf 3375437)) (node (node (lf 3288473613) (lf 774704901438930972) (lf 3288473613) (lf 3288473613)) (node (lf 14295867593) (lf 8412697192288196706376) (lf 14295867593) (lf 14295867593)) (node (lf 128108608643271) (lf 738671708655091732) (lf 128108608643271) (lf 128108608643271)) (lf 3424633)) (node (node (lf 48930482233353) (lf 136347495333928) (lf 48930482233353) (lf 48930482233353)) (node (lf 8634058123378647646346) (lf 1103496267847827476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13651122103079349665842) (lf 7674737332057157451802) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 119855827861544)) (node (node (lf 29139809902627) (lf 8265060173910305767468) (lf 29139809902627) (lf 29139809902627)) (node (lf 1794259) (lf 7674512142180183867400) (lf 1794259) (lf 1794259)) (node (lf 3211543) (lf 7674737344151785357360) (lf 3211543) (lf 3211543)) (lf 1008922873824018516))) (node (node (node (lf 900799099506311300) (lf 119852807700504) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 1026932871938015286) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018385) (lf 6125012663782550487052) (lf 53332690018385) (lf 53332690018385)) (lf 3227993)) (node (node (lf 14027071633) (lf 918820090991263772) (lf 14027071633) (lf 14027071633)) (node (lf 1630279) (lf 8486511192379956658252) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 828747003898052630) (lf 128108541542600) (lf 128108541542600)) (lf 9060024331)) (node (node (lf 1279039888305635348) (lf 981894675969933352) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14027432077) (lf 1103478676869480486) (lf 14027432077) (lf 14027432077)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447)) (lf 1116987274916986924)) (node (node (lf 30239724199971) (lf 119852807667764) (lf 30239724199971) (lf 30239724199971)) (node (lf 14967005335) (lf 7305604282303086018568) (lf 14967005335) (lf 14967005335)) (node (lf 3211559) (lf 127557308186704) (lf 3211559) (lf 3211559)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 286725) (lf 1117019160754192486) (lf 286725) (lf 286725)) (node (lf 15436406918) (lf 136347495350324) (lf 15436406918) (lf 15436406918)) (node (lf 14094483606) (lf 7305631303900850290696) (lf 14094483606) (lf 14094483606)) (lf 3457321)) (node (node (lf 221195) (lf 136347495383064) (lf 221195) (lf 221195)) (node (lf 1387172460461703204) (lf 1053958868151468086) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585320401457315872) (lf 693631314334793740) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490139)) (node (node (lf 1812111379) (lf 1035913683047727132) (lf 1812111379) (lf 1812111379)) (node (lf 13490512067) (lf 8412724220483030745172) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098570) (lf 720658409657204758) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060024344)) (node (node (lf 103914654638235) (lf 1008918473160097832) (lf 103914654638235) (lf 103914654638235)) (node (lf 1695823) (lf 1103496269055787046) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 7305676355290286866468) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 116557561364532))) (node (node (node (lf 1204363) (lf 3624206360) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 954875276826345524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 81000834017453136196747268) (lf 1035944469373550616) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548473) (lf 981894675969933370) (lf 1548473) (lf 1548473)) (node (lf 15504023779) (lf 7305703363693911605260) (lf 15504023779) (lf 15504023779)) (lf 3506533)) (node (node (lf 46732801155093) (lf 8486457122796149047324) (lf 46732801155093) (lf 46732801155093)) (node (lf 15638012103) (lf 9150639026026098540640) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 8191246163922941165590) (lf 15906676941) (lf 15906676941)) (lf 123154362794008)) (node (node (lf 6375596059) (lf 1117015860944044072) (lf 6375596059) (lf 6375596059)) (node (lf 14966972619) (lf 1103512763877933126) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907)) (lf 119856096297014))) (node (node (node (lf 11074084997) (lf 1008900880973791256) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1053962166686400564) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305051) (lf 7674737322161552801800) (lf 15101305051) (lf 15101305051)) (lf 3162439)) (node (node (lf 385055) (lf 85765396955164) (lf 385055) (lf 385055)) (node (lf 1728707) (lf 1117015860944044090) (lf 1728707) (lf 1728707)) (node (lf 15369789605) (lf 693635712381304852) (lf 15369789605) (lf 15369789605)) (lf 3441009)) (node (node (lf 10256524826167014998022) (lf 1116987273641295912) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99739700883462732043010058) (lf 134705744773128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 24696963120) (lf 747682206444732442) (lf 24696963120) (lf 24696963120)) (lf 1053928084040663068)) (node (node (lf 2886000675) (lf 1026915279751790636) (lf 2886000675) (lf 2886000675)) (node (lf 1008921229322191048) (lf 6493884492663606050824) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326221) (lf 828759099868315690) (lf 3326221) (lf 3326221)) (lf 1026930675532202056))) (node (node (node (lf 1630343) (lf 109955995058200) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 136347495383094) (lf 3154468903) (lf 3154468903)) (node (lf 1576312102422429726) (lf 7453151215494289850380) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178833)) (node (node (lf 3288604689) (lf 85765531271196) (lf 3288604689) (lf 3288604689)) (node (lf 15369576581) (lf 8486511190180933402696) (lf 15369576581) (lf 15369576581)) (node (lf 1071984270166999238) (lf 792714904183635988) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3187075)) (node (node (lf 85232590831888008332066826) (lf 119852807667752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1495239061920104460) (lf 936833392740794394) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859763) (lf 6494001599448057430048) (lf 1859763) (lf 1859763)) (lf 126453166161960)) (node (node (lf 88255274378863047984037892) (lf 9150539918246993887276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1744981) (lf 6493929528659879837704) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 127556637884486) (lf 3195163) (lf 3195163)) (lf 1053958870366240852)))) (node (node (node (node (lf 286739) (lf 85765396856856) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 123151745237044) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526963769429) (lf 6272631650169745866760) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 1269899) (lf 1008916274136809496) (lf 1269899) (lf 1269899)) (node (lf 1396146124410372118) (lf 1035947767908483126) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123710025212065) (lf 7305631306099873546252) (lf 123710025212065) (lf 123710025212065)) (lf 3244383)) (node (node (lf 12013707411) (lf 954848888547131420) (lf 12013707411) (lf 12013707411)) (node (lf 15503794375) (lf 8486529211176512684116) (lf 15503794375) (lf 15503794375)) (node (lf 131407546245323) (lf 828753600967917590) (lf 131407546245323) (lf 131407546245323)) (lf 9060122648)) (node (node (lf 103914654638221) (lf 1008922871206674472) (lf 103914654638221) (lf 103914654638221)) (node (lf 7449747535) (lf 1103478677137915946) (lf 7449747535) (lf 7449747535)) (node (lf 3113076) (lf 7674638258362913259556) (lf 3113076) (lf 3113076)) (lf 125353386082356))) (node (node (node (lf 1597587) (lf 116553870016536) (lf 1597587) (lf 1597587)) (node (lf 1053936882281627786) (lf 1035940071326974004) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1558297154224209946) (lf 828755799051681800) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408183)) (node (node (lf 112710479126669) (lf 1026940568519524376) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515681) (lf 1053952271081603130) (lf 1515681) (lf 1515681)) (node (lf 15772475619) (lf 101164465717260) (lf 15772475619) (lf 15772475619)) (lf 3424615)) (node (node (lf 83417800140907063963435012) (lf 9150593952646429409308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 128106595147913) (lf 1103464381204840456) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999)) (lf 136348502523928)) (node (node (lf 10625473221738958618640) (lf 94561624293420) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16040845519) (lf 114357061746768) (lf 16040845519) (lf 16040845519)) (node (lf 3416479) (lf 891813892429758502) (lf 3416479) (lf 3416479)) (lf 126453166161974))) (node (node (node (lf 1155205) (lf 3624304664) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 1053965465221333044) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101305045) (lf 1044949471886704648) (lf 15101305045) (lf 15101305045)) (lf 3293511)) (node (node (lf 1695889) (lf 954848888546983964) (lf 1695889) (lf 1695889)) (node (lf 15235342531) (lf 9150503904843137646664) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 828750302298767380) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 48929945346069) (lf 112155286732840) (lf 48929945346069) (lf 48929945346069)) (node (lf 120410416455883) (lf 1103490769752735756) (lf 120410416455883) (lf 120410416455883)) (node (lf 958547) (lf 891813891624452122) (lf 958547) (lf 958547)) (lf 9328558120)) (node (node (lf 15235063971) (lf 7822320301741961707564) (lf 15235063971) (lf 15235063971)) (node (lf 1008921229322158224) (lf 5534689829625983565832) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260687) (lf 909828291207708714) (lf 3260687) (lf 3260687)) (lf 1008918476045942860))) (node (node (node (lf 79790579942186610048679940) (lf 123151745204248) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189365801) (lf 1008916274136809526) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843423) (lf 1044916486805815308) (lf 1843423) (lf 1843423)) (lf 3342673)) (node (node (lf 10805715085) (lf 981870486713958428) (lf 10805715085) (lf 10805715085)) (node (lf 15369674885) (lf 9150611991234194735176) (lf 15369674885) (lf 15369674885)) (node (lf 1071983720075411622) (lf 999900282278887444) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3416479)) (node (node (lf 119857237680266) (lf 136347495350312) (lf 119857237680266) (lf 119857237680266)) (node (lf 121510062301387) (lf 134702523777060) (lf 121510062301387) (lf 121510062301387)) (node (lf 958565) (lf 7305703374689027883040) (lf 958565) (lf 958565)) (lf 94567328546860)) (node (node (lf 125355869642914) (lf 9150593961442522431532) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531287650685304852) (lf 675614716802023432) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3522845) (lf 114361558040656) (lf 3522845) (lf 3522845)) (lf 1026940571136852058)))) (node (node (node (node (lf 1106053) (lf 981870486713761816) (lf 1106053) (lf 1106053)) (node (lf 1333091880732491784) (lf 918844280247222324) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 66526426865689) (lf 7453223270889304653832) (lf 66526426865689) (lf 66526426865689)) (lf 3522861)) (node (node (lf 24740957921293) (lf 1117002666804314136) (lf 24740957921293) (lf 24740957921293)) (node (lf 1396180759362191382) (lf 1053965465221333046) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123709958095008) (lf 828752500785184780) (lf 123709958095008) (lf 123709958095008)) (lf 3408225)) (node (node (lf 14161207443) (lf 8043681221830785957916) (lf 14161207443) (lf 14161207443)) (node (lf 1646665) (lf 8412724223781565628506) (lf 1646665) (lf 1646665)) (node (lf 1071986469458690250) (lf 7305703369191469744150) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060171800)) (node (node (lf 8117414157133615939732) (lf 1117009263874179112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6375989319) (lf 1103496269726875696) (lf 6375989319) (lf 6375989319)) (node (lf 1941725) (lf 909828290805055524) (lf 1941725) (lf 1941725)) (lf 128652189450292))) (node (node (node (lf 872488965) (lf 126450682626072) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1008922871206674484) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066955) (lf 1044931879700398088) (lf 122610245066955) (lf 122610245066955)) (lf 3359035)) (node (node (lf 112711552966797) (lf 1035951066443415576) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685025441) (lf 1026932871938015290) (lf 12685025441) (lf 12685025441)) (node (lf 8634112179769926238370) (lf 5903633724897170210836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 85771907383428) (lf 94561490010152) (lf 85771907383428) (lf 85771907383428)) (node (lf 128107132035209) (lf 1103473177297993736) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076833839) (lf 720660608680460314) (lf 61030076833839) (lf 61030076833839)) (lf 774704907143184412)) (node (node (lf 10805813393) (lf 981879282806980652) (lf 10805813393) (lf 10805813393)) (node (lf 6510223437) (lf 134706148212846) (lf 6510223437) (lf 6510223437)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761)) (lf 116557292929082))) (node (node (node (lf 1105927) (lf 116553870114840) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 1053968763756265524) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832803997) (lf 5682263784414951669772) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 1187857) (lf 1035913683047612444) (lf 1187857) (lf 1187857)) (node (lf 15369576643) (lf 8486457146985404858440) (lf 15369576643) (lf 15369576643)) (node (lf 13208400238163494748198) (lf 6125057704176870785044) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3252619)) (node (node (lf 18143619751945) (lf 125351036878888) (lf 18143619751945) (lf 18143619751945)) (node (lf 8043708269824413548682) (lf 1103473178103300116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 999900282681540634) (lf 811091) (lf 811091)) (lf 112159246352424)) (node (node (lf 12013887651) (lf 8633977040986658373676) (lf 12013887651) (lf 12013887651)) (node (lf 1745107) (lf 6124985639985762959368) (lf 1745107) (lf 1745107)) (node (lf 3195157) (lf 909828291610361904) (lf 3195157) (lf 3195157)) (lf 1117004867103031372))) (node (node (node (lf 79791760605869320014209030) (lf 109955995090968) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879678096) (lf 1117002666804314166) (lf 11879678096) (lf 11879678096)) (node (lf 14967070927) (lf 6272568601973985820684) (lf 14967070927) (lf 14967070927)) (lf 3490133)) (node (node (lf 11879456905) (lf 1053928081825628188) (lf 11879456905) (lf 11879456905)) (node (lf 1026937276696379524) (lf 8486457149184428113996) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 136904835899593) (lf 1044949472692011028) (lf 136904835899593) (lf 136904835899593)) (lf 3539325)) (node (node (lf 18143888236557) (lf 125351036928040) (lf 18143888236557) (lf 18143888236557)) (node (lf 121509793849485) (lf 134705745002532) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007269) (lf 127555698163744) (lf 2007269) (lf 2007269)) (lf 954857688331354156)) (node (node (lf 125355869642884) (lf 109955995058228) (lf 125355869642884) (lf 125355869642884)) (node (lf 14832803989) (lf 6125012661583527231496) (lf 14832803989) (lf 14832803989)) (node (lf 3277089) (lf 130857454469230) (lf 3277089) (lf 3277089)) (lf 1035951068658057312)))) (node (node (node (node (lf 1597573) (lf 1053928081825431576) (lf 1597573) (lf 1597573)) (node (lf 58826892337187) (lf 1026930672914726964) (lf 58826892337187) (lf 58826892337187)) (node (lf 66526426767385) (lf 6494001586253917896712) (lf 66526426767385) (lf 66526426767385)) (lf 3309873)) (node (node (lf 42334217805837) (lf 1117004865827602456) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414162721943142426) (lf 1053968763756265526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683)) (lf 3375461)) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 48933703852041) (lf 9150621008329054142554) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071985919098699946) (lf 101165136805910) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 116557292929048)) (node (node (lf 2214846491) (lf 1053962166686400552) (lf 2214846491) (lf 2214846491)) (node (lf 14027448519) (lf 134703463465030) (lf 14027448519) (lf 14027448519)) (node (lf 1958111) (lf 7674737337554715590692) (lf 1958111) (lf 1958111)) (lf 112159514787894))) (node (node (node (lf 2483134469) (lf 94561624227864) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 1117009263874179124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 999920078253867162) (lf 101164197281800) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506491)) (node (node (lf 7527046286980976582794) (lf 1117018059967332376) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 5033746499) (lf 1026940568519524410) (lf 5033746499) (lf 5033746499)) (node (lf 195720855199780) (lf 6051225691885624573972) (lf 195720855199780) (lf 195720855199780)) (lf 3285391)) (node (node (lf 954848892909928580) (lf 981879282806915112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 58829174317131) (lf 1103492968507588616) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911055) (lf 738675007189975066) (lf 16040911055) (lf 16040911055)) (lf 954848891969896476)) (node (node (lf 123156108116112) (lf 1116987273641361452) (lf 123156108116112) (lf 123156108116112)) (node (lf 123709085573321) (lf 5903588682303826657288) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 891803991590617126) (lf 3293449) (lf 3293449)) (lf 136348770959418))) (node (node (node (lf 581639) (lf 126450682724376) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 116553870164022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1576312652513886286) (lf 6272559594774731063308) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3391821)) (node (node (lf 5435957261) (lf 774704901707366428) (lf 5435957261) (lf 5435957261)) (node (lf 15369609417) (lf 8486484168583169130568) (lf 15369609417) (lf 15369609417)) (node (lf 131407277777095) (lf 6494001592850987663380) (lf 131407277777095) (lf 131407277777095)) (lf 3449251)) (node (node (lf 1269787) (lf 3892756520) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 134705744871444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 6125057710773940551712) (lf 2007267) (lf 2007267)) (lf 123154362794024)) (node (node (lf 29140078370853) (lf 9150503889449974857772) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 666607517547266056) (lf 1728707) (lf 1728707)) (node (lf 3227927) (lf 1044943977012838448) (lf 3227927) (lf 3227927)) (lf 1008922874092453972))) (node (node (node (lf 109960357789828) (lf 123151745237016) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 981901273039798326) (lf 3959873587) (lf 3959873587)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (lf 3277145)) (node (node (lf 14027202705) (lf 954848888547098652) (lf 14027202705) (lf 14027202705)) (node (lf 12027628456416746422278) (lf 9150593979034708475980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093896) (lf 7305604289999667413014) (lf 136355080093896) (lf 136355080093896)) (lf 9328574471)) (node (node (lf 1279039888305635340) (lf 1008916274136809512) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 130306155323533) (lf 101166210785318) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647)) (lf 9328574516)) (node (node (lf 88859811084653856798556166) (lf 123151745204276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600663) (lf 6051252706886319079432) (lf 14161600663) (lf 14161600663)) (lf 3260711) (lf 1117015862219309152))))))
set_option maxRecDepth 524288 in
private def p26872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b022fcc6930bf11a4635f86908cff1afc33f45f78d7e17da2d2c6e90b49163e37b858e8de31bd42c746d58de6163a369c6f10b1d157636a855c8d9f1b4c2ae45ab8d9e157200ac5ab0029169e2d380148b4b169400a4ef981c2016477c4eb18ae63ac2718c0fd1c610d5e04983568183023406040bd811a02f2266c57709990d66049835886bb024c1ae420580ca0812103c065040d08c60488230845702441154e138122384a117c091045d162e2ba858a87f315e41fc431580ce0c52040c061010102ee04680ba8173023405c40bf811a02fa03ec06100f938160478e0482db023c0b6416b811e05aa74dc0f91d35082603282089dfb149c2ce407980c601e277dc15d03613be675f806e9def12cc0194ea186fa0f2a669c6270c2b1b2c30a4c9181c63a820cac52b0542095a0c9c1950b36064a30dc61b02ee05d4633461b992205e4669414980c60522306c61b0c1901e602180789deb010c0768e368cb7190c32d4e57808e395a2f2c6e70bc90516082814b02893bce0f18e1091bf05e446f4ef180620be2777c1c903e5173e1878406819303242e786bf0d221182776c061008e01f2775c3ab09dd3ba62e780c89dcf03fc1cf80d49dcb03fc771c3a101a905260a4801b00f13b8615f8e8c9dbf191c2db4edd86c20f2a74ece9d03693b6e32486578dd2195a76cc09101a90d6e049835a8b93016406485c90dce16dc039800703ed3b5e07d81be86bf024c1af4ed59d5606d2769c0cf04ed3b4601b80a48c1f16ec3074ecf8712016415f831b0601173606485cd0b7601ca2e9c5d30191051e02c8151028d3b36282834c8b5301642d44ecb8b9203220fbc1f703fd3b2602c820d007601ba30ec5bb0c393a2e00a80c91d161692308c6930c213a3e0488e8e9d8f072c12d4ec582163ab2328c6430ca13b0e02682471d83072c0f645cb8b96032275fceab035d3af602c80d9014201c475dc5bb0b89088e04482228c731bbc31c4e9d8bbe17d2494c66f0c86171a454c08d01e2093474e481f903e218451e812511ed207e40f8123024e24a240fc8a90256207a75cc5850ddb163c36d86ef0dd93ade31386078d96181a2c3c56d07aa105c2c34eb58a5e13a236ec6df0db917462e880c88ce31bbc3384eb38ae609f41444eb184fa0a1a757c3a301a916b607685ac9d4b15cc7524ead80c60522752c27d1d49182e373860a9d5717d42ddc6d70b753a8602e820f1d413aa602d81469d4f05440d74ea5850e3a8e735829c8c6f1be431b4e738ae60a1c739858480f7011403d4ea1807201ba2e1c6e90b8538562ae858f1c2a1b3a740c55d1d021a7a74ec04d01713a5e374860c8c0306ec15d45fb80ba3a722d6c08d008602e22d1c5fb0c02168c2d685b70c9e3a5a325c5cd019116a606485c90b9a168c2d485b70c963a5e74b80729d3f1b5c3254e9d838e07fa74dc0471c65186e374861a9d33024c1ce80d48bbf1b5c2ef461f8b5a187a74bc0090601176e37385da9d0f016c7434e9580b600ec07081511d2701bc73ec0c91cfa16da101c06504053a0e74185fa9d231b9c2fd45e78dd2179a747c1cb0461191e37386469d1b03242e685a90c960bfa745c6e90b953a262f881b082df023c0b74e8782123a1606485cd0b52177c0a34e838dce16da2ebc6e90bad3a0637c86ce845b02441164e7f8b5a180235bc6ef0d6d07de30080c90b5a17420f7c1ef003a07da73ec6e70b9139ee03281c9040501fe030807e8d93151c2d8c5b10d91388e0248e228dd71bac2c74e7981ee09da03cc0f500f105c604781708c6b0bf420345b58b6a18d2735ce6b0c6d074e0e981d50ad5397615184591cb916ce2ba84f50b15161e1f686770b0e16cc3714e77835a121a73ac16102f939ce36d86238dde188a736c58f091239b43764e719c8200ca316c6f90c5939be24286711cdb1bbc34b4e6b8df21882721c2890c4b163c72186248b5f16bc376858e8da31b442ae45eb8bd619ce36f86729cd31a1c34e863e8d031be43404e678d021be436c4e6583761272731c4b70ad539862f58e5f8dbe189225bc02d005e12da72ec1b7015e066270cc55f1c31396e151859c8d3312141e8c6dd0dbe1a621e3c3c7019e0f4272cc01b005e0bca08ec40107f6047272bc06101ee01e2715c2cb1c55395604983a505960d7a729c10b026d394609b802d03e5393e150859c80f7018407a807a80030024002800107160c6417f81470c9a178635f85e09c9b0c54725c4dd0ad5392606880d30065391e2b784bf1c8b163c3518e438dbe1bc2720c1cd039e15aa71fc3af01a938f622883849c7715942024e3981ea06fa71bc06100f11a2e373868a9c6b042c09c4e3380c20cdc03e458d8aea1632718c49107420f3a717c061066a01f2716c3bb0c8e1b9c3334e2b81260e941ab4e2989261672246c48d0b39389e0df848f0b39388604982c51c4138961cf8067064a0b0c18a432d80c20e7c19683149c47018407c833300f538861b6839d06ad387e2be841d0b0d387629585611c371164152859c9c330a8c22c859c9c2f10ac2c786811c2b1be43754e1383a208aa708c56d0b0a12f436d86a18dde1a82707c23d1c1b163c30a86cb0de5382e2958e0988a21672703c34308610efe1df83c501a9381608d816c9c0715b42be8586841307441044e0183f6084a2c1c56d0b0537fe1da83b915fd) (q (ReplayFast.packedGroup 6 0x5843f850438126023c810504181261de47b3877aa07f16bc317503d811a023c6638d3702f6321a797c56d081e1d040b08f2ea07711bc24b503984fa390a81bc3dd088540d601b80711d761afa3edc7db081e1fb2819c7e7081e1fea800c571081e4002818c5b10da93e8e7d186d2a05f3ee41f5502d8b360aea815c56d1f1d1efe3df879b205315f481150278512409631586e50b09324e0bc8c92a04715b475c502187ba11d4222501f9aaa05e4657501d809e02f280dc2210dd618dc14d41d983ae07642b550198392081280bcfc1054a02ea7abc2c31ead40561ca82bf09a60c12809c35906be40462258f9aa01f022c1c98644a01b03c412280bca01703ec06a5009873e0f2a803c1cb045540161ea842c9feb018c7fa5003894612f27a1c0551e8540063768e029fff151c2d886e09ffb0afc1c8831d1eeb3dd417f4ffb98d6055462a4ff98a3e148c1ab4ff7829a056c68c4ff580ce10227f9c3ad0b413df607e80ef18d10a5e1c5831b1efa0c0a147c28f0aaa0a5a7f8c0371fdf0d8c0514fed80a204f27f5cebb01413fa634d86f09fcf148c28c4fe5823211d40b84fe3820a042462b4fe188de10127efc11902e13a1602d8e849fbb0154306c4cb03e502c613a82a10a5602c412d422384c209cc30682229fb709840e2823504493f361d28fcc9fb303c405e4fd788b202dc0ce4ee585763b9424e4fd5894212f27e9c6950d3d0506086816a8277050400d813a9fa313dc2c54fcf8ae21b527e6c2cb06293f2e2f781809f931a7435c4fc78ab212f217dc5730da90bc6178801f05f53f1636a8fc38b62152a7e0c0f301793efe02783751f7b0b141794fbb84f618ac1434fb98cee1bc27dbc66306d13ed622483d907f13ece33886a10976155c1f54fb18daa1ad428642c78aca133402a82c705e53ebe1eb83f89f5b18ec72f8eb29f5712a428b4fa988960d4c21e4fa78d2e12127d2c6770dc6160a7d1c67307d93e8636e83ed0aa6160a7cfc4ad095600ca7cec3d908793e6e1ee843e837306e406a463f8c7e1a1c2174f998bde163a7cbc5730dd609f431b829e9f2b09f414f4f93839608ba7c8c56f0da93e3e376858286cf0edc1b34f8d894614327c5c3d50861002e02e864f1d3e39fc325800b03fd3e2604680ef01a93e1e00d81ec9e8b112c22146cf89aa1ac436741af835e3d140504f85809e02ea7c1c05103e53e062e186489eff0c047becedf00e53b8e07e8ee29ef715dc0f94f79895e145a7bbc45303393dd676f80709ee7010c05d4f7182263ab2239c4731edf0f7421e4f6d822605aa7b5c4391c093da607b8e2f809238ba7b3c3dd088e11a421e4f65821a060c0b54f418a423d027b1c0ff04ed3d8601d80729def12d477b4f5f88ae16727aecef503250b3e2378494859b0b3c166856a856f064415b859c9eb70e7c18a4f59827a115c0cc4f1f849e3c7a7abc32706293d561c6864485670acc2ce4f539d76028a7a8c53d0b411ba61cb86e89e9f018c06a4f4d88aa16727a5c4af0a393d2624183ba9e8f018c7574f458b8617ca7a1c2c905ed3d06254851c9d573aac0d84f3f84fa0a6a719c0f91c653cf622a83f89e7716dc2ed82589e7317c40d74f37890606c279acea9002b178400a4f33873e0f22128c25304a21672798c27f1e5f0a74796c6370dd53c2678485b6898f131c2b54f2b80620bd2794c6450ba616dc32880731e4f002417f4f1b8a463c6a744c6451d113a560b9813e8bab3a542ea4f25804607b2791c5bb00e53c861d682c306293c7e1bf80bc9e3b149412b4259834a0424754425584b2166412a4f1b83da073c28e4f1985860c9c17b4f178cce0eea78ac5e11d513c4e72284bc9e23132c17b4f0f8d0210aa75fc039033e3afc0384f0d864e1b9a785c1110ad53c262ed81469e0f03cc1be80bc9e0b0b0c17b4f038a4a096a780c5c51dff177c7544ee781fa06fa307c60f00e50b261648ed1858e15aa766c04d04a60e0c05e4ecb834e191275ec46f0b413a562ed8ea89ca30a44726c62d0c411be607a86f7808a38da37ac6f10d361212379c6650de11bbe1ea83ea8c333a4430c82728dd3069c74341f780ba07da373c0671c99168e02f85a28dbf068474a46d781163b32368c0851d791b2e0288e50828b06840a246c180ce3b9a0a3c1a1028d1afe0428ed080e70164039406f80b201ba03ac05900e901c602c807080ef016403b40a5810a0292053c085014d0896044822482cf021c0b3430180be0c02050c08501410d26045834885ff017c17f430580be0c12181c05f0605080602e820083ff01740ff434781160d1a1a5c08b0695028e04280a28d770edc1b2428b8ae60a2a144c57305110a362b9828c87e315c41f843ef8ae20fba1f6c57107d90a1e2b98286844f0224113434d81160d322c2c56d0b0916262b6858887d715c41f544bf8ade12fa25dc56f097512f62b784bc8d5f1b7c36846a38dbe1aba318c6df0c611a7636f86a28cbf1bbc32f45a78dae169a33ec6d70cf9176636b85d88c8b1b9c76546418c8a1902315c6450c55185e32286168c13191430445ef8c8a17ba34dc69d0d351a1e34e86868cef1a7433b46658d3a199232ac69d0ca917b634e85ec8d6b1b2c35d46b18d961ac2331c6cb0cc51a9636586a48b571be42d546ab8df21ad234ac6f90d55190e32186948cdf190c33746938d26) (ReplayFast.packedGroup 6 0x3e8404b80150e4a1df43a4809908a2027481e87f2813b1df47d0874904fe058404e9057101102763be8093011a00640488029011e3d0429188031c7a14741e084af09f21e640fa81e51a810266046808f0fae027c3b783410fe5020e04b827f002a1c94049809102421df4140873d0fe60a0c3eb80830ee22022041c01502421c9404b827f05020a0c3eb873d0fe61df43808093011a020c00c80910052023c7a088030f3207d40f28d3d192e365c6c2816302ca027404c821b043a0cf21a0c16119010a0e06880cb0126023422a82831012148c1c242838efa414480d4281802a04843be809704fe1fac2b8828105060d0480d8808868b15fc2528e148683024c04885230a3a127c2578e150afe201a141c093011e0f4c1ea8f450fe50a0606880cb079a1c9400a81210efa1ffc3eb80930056006404883b7050220247a082f8850308846e8418183c212fa0bfc1fb0d9d04a61da854482431c942c6409b8126023c2268440812f0054392858d0f690056392905301261c34382855d20521cec3d587430e821e8c37f856d011a020c048808f02c20f542c786eb0bde1a043558f8b085a025c3cf809f068231fc639818102fe08740948121002a051204bc39302c21bfc04680830122023c22887150f6608841a28c7f19f62d8c04b809b0352156414182810a12169429985ca8e871cf43d381610126023400c8091011e352c6408221013e08e43d9879f1e3634f2394c3d71fc11c5604980911e82023401580190a4641ba2aecfa10f561c547d087df0f5609fc2be856d0126024439484170e86165c22c844d0f9e1fb41ea855d0ff61dc611083431b9d157604980910a3a127c2ae87478cee0faa3a1c2a3011a009c00c808f027a066a390c6770ab91c562be8fa10546023404784570336047c3c690251d651c1638a87430e4215b43a38ea30e091d1e2b6808d011e0a8c22b819b023e163c2d7862b0db6387c7598710870b41b41c247218e8611ec80087208e871cec15187428e2b1c943b887470f461cf43d3816102e611ec065808f20821c523a3c17308f615b413f85af0db61d1c70190431e5e1f6a3a3d0530e4a1c343b887470ada1dd4369869d012602441eb84050b3e147c24f84ba8e8f15b42c7864104fe05cc3bc873d0eee1d1c14e4779a0361f9a3bac57d08f615b4049808d0122023c2d786db0b0610643bb87751e821f8c3e3873d0fde0b740b087d3013e32023bbc27f20351dd60b9808d011e40cc3e5873d0e8e0b743ea8c808ee31c94207808d011e407c786470d8ee21c343bb4773999e330c0bb8c628edf111c81e47378ada103c7c7470d8ee21c94829873d0ef21c3422b844f0e6e05843bd470d8e7a1de4049808d011e1c343b7873702c232046a88cfd1aaa107c0aa877317f60b74199877506c6354a3bdc7370e1a032c047877b208306fc0d68d308edf15b4046808f05463e840cd877b023e387c3b786db0c463aca3bbc76f0e1a09fc2b68777082e049c14486290c5619dc37283ed1c3e0f54820506f870a0f0417b506d85ba0f3a835c2890c561b942c15045811a024412d82550a524112834c4bd20cf1a94313506584f6048c144506384f60a227d0c2a3011a023c7d050618afa1612739c27b1ce5417e2278fae8e8715b43bf87430e291f5604f87d49d1733240bb8c5a867b0cf41a08e8a9f973f2c2c747af8afa15ec3d7505d8c4a3ac2392c7250531415e1108b62a07b024c047846b08811fc636e85848e8f1fc43a34fa188a606ec0cc4f0d8ada103c37886d30cee3e82390c56d0e421e8c3ef8ea38dda387a392c72505460abc7ac4e4384f61ef63de8288999b15cc3694cb5824e0a2433c879a8f7b15cc31247b9868610aa3cdc4110f030f541f6474384fa390c046808f023e049c0cd84570f451c960148027050a414c39280d1005615d41eb84071e1a162a39ec093011e112482b4725804e006409b80cb1c6e414c046808f0e6a1c943cd87150e761dfc3d1827d051218a42f686770e7a1d0c81e809307aa1e9c7b3905d0f551d0e39d80cb012606ac0df817d02c21d067b387a68e7b0abc65a47358e6a1cf4388812b0e411cf609281230f0d1cd63828739024e1d02392c725004e006409b80290406414c06587410e6a3a8c0df47358eb61c8406580191c6e02340478cb50f02054c0a88bde8e4b009c00c81370052080c0658e3720a61c9439e87050e721cd413f82890c4218a43168677055e1e043dc8bcf02a60fb41ea90430e851ee613f815102ba0a4c2a983ec8f03332c5e9820f055a3332392c027003204dc0658e3720a61c9438c878104f60a2431486770f7a0abc049808d011e32d47b387b907aa40f61f6815302aa2f4a3dec71901961ef40df905c8e4b009c00c8137019638dc829808d011e410c3928ea3037e32d481e816120ba1fb281ec08f17a2055481e4cb5996a31540bb8cb69d47414c068802b0b163af423782af0812126c26f832b06291c9613f87110e4a0a240b08ea2a0bb10440d68cd4a0b70fb482cc2890cf318ac33c4f59811a009c00c808f1eb2064a82bc3d90885415600c802903d9414e0138eac89b7136c2b550518ae61e62827c3b11e5b1b542d8854496c70244047829f16c63cb2826c2a1011a006404880291c9e412e7bd825c8d931b2436a50498daa411e35284baa08b006401481f28fe3))) (q (q (ReplayFast.packedGroup 6 0x3c423fdc7c90ff51f6e26587da977f2efc6998179191d2efe0bd817519052ef603380631a0a0534668480386a6145a1a3c2bf068d1f860d28e868fa31b6c3d0c623050d1e763ce8bd3177205dc5e8479d8f3a2efc0bc8bf28f3b05ec0ba8bbc8f0b079425f47658026001c7bf476180c601845fd47578b6e191c17f47539f02028a3a5c5291c9d1cf60f9872d8a52167238dc58b0ea61e143a5872d0ec21c6c2c6875718fe0abc39e47618e9613dc27a875710061e823abc7530f3a1d2c0328017004616340f987570e7a360415c82111b551d5e106820f19ba0ae46c847538f0a1d2c39683b100ce01843af87070ea60ce427b84f50ec21d943a683b709421d5c25d82dd0d4e1d6433b812707e11e763c2874b0b1a162c0308021002e1e74383874d192e04f43ac812717bd1e7603280611852005c011879d0fc11e16030874b0e5a019400b8023062e16342c587d118521e1463f87e183e6306c10582ad18691e1601280170ebe1e1467d47d1855e1f040338063063634940a88d788f830ee4393478589ee0ee43a9474b8f0a1d2c38347858e5a1f043c28d970fa11e16387878b0822325c3c247d18762019c030833909ee1fd41db87d105ba1f84208872a9b2f078c7234c7f89e21e741dc8c7e9aff019c0328061184635fc1088da89b2b019c03184069b1709ec6c2c1e31a8135467228fd48f3b13c427b879c9a97082c1068c349a833f5469ed067050d33ee64b82f68f8333ec64b87c09a0715bc7e24cfb8e4e1c6c64b840d0e3d337603180611a1a306c0a88d64999f083c0ad8cd88e97325c3a547e397ce053c5ec473d80ca018c0308c291a2605446b6472d80ca018c0308021002e162c39e872d1852371468987e30f4205346728c9702791f8e06980cd0fc51e86387870700ca005c01181f30e56078c6c0472d80ce018c0108017080e325c1e9813d0f421c9c38f840d0e3613d427b872c8f43019403180610f422f940ad8cb88f4301940308155029e2f5a396c7070e261c3c395872d0ae609ec0f184a11faa15fc740473d8b161cf43d08c9780ce018c3f2c3d7080d1e863d084f50f821c9c38f840d0e351f063e0841508221f123e0c7dd08361f023d0c8030e9631fc20887e503f61e8263fc7a903f61fda3a5c75f08221d6239ec58d00c21cf43a58c4c8fc713dc1e7474b80c601845f780670042005c203858b07ae04f45ef874b1006052c1578c0a8e97034c0668c7e8e7b019c0318021002e1cf469484070b160f5c09e8cf5029a200c27a84f10fc51cf62c6873d01a6033403380630042005c203858b07ae04f465e874b100631fe27a83ce8e97018c0ab8d0705723fdc107874d024e1d6239ec0d3019a0f3c2c580d3019a019c0318021002e008c27a84f7100607cc1e6814d02a2101c16e813d19aa33740df873d041a38743a54c738f521fdc0fd875e90071c1c401871297f72d8c5fd8bdb00c6018461bc14b17d12fee0318b6300c230125b1cb6302a2055c65d4b63999e05346814925841630da403c2a51fad20160828e84900707ec3964801889a16723fdc06500c230846d382111af91f26107820d1b151e763ce81fb0f911fbe0fb87ed80260c123f3c20f0e0d1f8e38d87270e561f5438f47df80ce018461c820d1b291f6e00b802303e51f5635d8fa68fa7034c06683ce8f9f165482547cb8b7a193418d82ff001201c22d1c5a303fd1ed608c810f032d1ebe0e187ab84d607fa3bac3bb1e4619aa021c0430ee91e8e72483148f3f0eb418a4793895e147a3c7c4e320311dfe1ba877d858a0d5a21cc43902e11dee0e982028ef3016c0d485d08eef03bc0c280b885a70f7c169856a88e7112c1a784728eeb03b403e47718e9e15aa3b6c1bd078612623b3c2a503323ddc3b1c10d02e11d3e1d4851105a60d62394d05f1d8a1ca23a4c6d50d6a141a3a1c6b50d091d063a087431036049c4924743824604ac452474190ba23cc0928a388e7b1cf43b081df0f1d1cf60f281e10e991cee032820500520352392c6db0d4212ea38ac3d70ad51c36022807e8e0b13f42c54701894612ea37fc5530aaa416a379c45309311b3e1ee843d1f9a102a35dc40d1f6517be0cc8197009602f22aec6650d4d14ce26680551f7913e604f83c18daa198c1b543858de61aea1a0c531094a141a19ec2a50a5602dc12d4283809e0302140c09301223d2a0b2c1db024315cc82e40d18e4a163404b801505421c940688093011a024409084fb1e8214a42a0825b04ba09b40ed8164843736946d885051b750596014820302ca201c3da876d101207ec2988dba82cb1ebc2c286db0dc2188c3038eb10efe1e4c700874e82430054150872501260234048821b024205947a085250a3a1d8c12d825d0a36127c13681db0a5e151c10e84bc82cb1d9c06887690a8214c46fb41218f5e0054150872501a2024c04881211ba637b42c286db0d4205942a088050a0a37da0b2c093011a02447a085250a3a200412e849f03b612f2090c02904060054150872501a2059409082810a810486014820302ca04846fb42818242024c04680911e8214943d6825b04ba09b40ed85471faa087634e86c68243024c048852f0a6204843d9421b8052080c39288070f6a1db40b2c1fb1b710486292851a813b129c04cc30f09d5005600a809782421efa041c56d0dd90056392858d0106) (ReplayFast.packedGroup 6 0x302c035c2af00af320c030805700d605340a78c3e80d704c4031806117d20c7468f40579b420c5c06980cd079e01ac1b08c8300c2015c18b8777179200f40318be9020a092c60281a11e021752035cc83023e0c5c06980cd004a005c2ec405780ae01ac383405782620c6c0328057028a36cc6f88ec90fb636620a2cc830072015c0378317028a062c3ed87fa831733ec63f80d3019a0f2c13b83791c9d05160338bfa80af368412885b70bb616e4641803902620c7408f831700ca018c02b86fb0f6e35d468f8db50e6605140d081051bd60e4415f818a8f6f320c03185b70bb604c418d8d731a3a1d160d0873f820a3aa20c5c18b0b4907f60d48ea8831707f432241318316019c39f8131062e314c12587d28e7f0abc0984733804a005c393c36d1c423ed417945d98792417c179425197e6092e2488ff4831f063c2ce413180ce04c46b8824b055a35ba125cc83031604c4033811f00ca35ac1078bbd0e0d04c60c5806700c61c9c128824b02620684691831f1a4904c60c58c8302ae019c0328063026236f46918ddd020a1d12098c18b1906055c0708039062e019c0328063077206c42fa85bb0bb201bc39f8733192234440988dc08e67019c0318ddf1a2e04c65e8810507ce04c2125c2510496062c0708c830072019c08f80cd00ca018c39987b707720ab45cf8daf1a361f040d08eab08a63ddc3ef8ecd0b391ede3938067055a378a399c2510316320c0ab870284a31c9c6418067004205cc0ba825102d63572128cc8302e6062c39982508e8b3c246484733804205aa128c17502e6055c0708067019a01940318057002e2d945df8d451a9e33fc05d81a107020dd41c18d5b0566022c1c48d4d1922098c73e424b8e4e166c24e87270316320c08f87e904a202540bd81930f6e0ee403280671b7a1ccc5e5820f0fb2092c6ee42518e4e1f043f48c83023e019c1288193177e32cc1dc874484a31fa42cd85950b32062c641825117960ee43af82b30e7d2f2e0ab803900ce01940318dbd1a4635746cf81a102ea083477c47c18e4e062c641815700ce1f046f147e980420a8c0b547b785461d12393c31701a6033403380630e4e06840cf81a319fe349c71e846b079d1c9e18b80d3019a1c9c1e7473f9ba2019c6bf820d1b191c9e39f8727062e1dde06980cd1d411c9e0c58c8302ae047c3bb8f770e4e1c0a3bbc18b1906055c07080390bea16ec2f985c3062e034c06687770f6e3b7405147d9802e3c923dbc59b0b2a166403380651956327c64882b3194d1dde033802102e605ac5df473f88f6062c641815701c206d2393cc830e4e05ec18b8cfb00ce2d3c2468ff48e4f05cc066801706fa02ea0c5c06700c2320c61c818b189117560bd80db0145062e18b80cd004a005c0c583e7081a0bcc2ea87270e7e11440df472780c2019c0318beb029e0084797872717fa35e4204473f99e201840338b3d056a16722eac31703160f9c012801700ce0184179836119e2018c5f5814f020a05cc22c85d5179600f43bb873f17fa069475485dd0b86028c06e8f1a8eef047c153819c8e7f01840338b3d030e16722eac317004a005c179845919e2019403380611846018c5f58b3d1f7e0df405b8c45188e022c1c482b31866098c0758e8503420694603877717f9062e030806700c62fac0a7811f00421fa42ea8bcb0e7e2ff40b6818b1f5e1c7a39fc06100ce018c5f5814f023e1fa42ea8bcb019a005c79180bb0e7e323c3ec81610f6d1cfe647873e9e5f0184033806317d6053c60381750e053c8e030806700c62fac0a7811f0e3e3c4622b8fae8bab0184033806317d6041471e8bfd034a17547884f1b857230ca3f4c06700c63ed4204845d08d21c6c3eec7dd08321fa2788c03d02f204c26d4c025002e113c6d44251802e008c12881ec9d570544755806e9d4708ec0524e8788c2190c2f14e8180ce018c2b2840a9c7b00840b84e1f8c560a3270ecea90bc6190c2324c839906385622e8ff49bfb038c10782631bf7191474285b7000a01ba6fbc59d056a125a6f2c31b19e936860338da118a7314c18e831b1bdd314e6f2831f1bc5313e0308df718a60c646274df7863a37da629c06118a537de18d8dfc9be7071c0fb4dd383ca0a3483384be8bf7099c2fd4cfb81a6033467d4dd184da083c6bf4da988a20bca6d0c06700c230e461f8319187935e6234816c9907320c699c46f1fe9341611b823b181d33ee1bd83ca99e3009400b82f70a4e0bca641cc9719061c6c3fe87dd082633c42c44cdb99b6368267bc555051133c636d867107e1336e106875e990711ec641831701a603341e78cda99c7129c2664cdd8aca101a492c9251855336e1dc871b00c233746264c838772336c18e86991905334625084ba9907336c18e8cd119060ee418b871b01a603340328023079e37146718da1041a1daa671c4cb1f05336e1dc83170e36336c66ec419081a325c3f44cdb81a603340338cdc99a30ee46688cda99bb0f3c6fc4cdb862e034c0668067079e37ea668c31d07720c5c06980cd079e37f2641c3b9062e034c0668c83079e33da641c3b9062e034c066806719060f3c6784c8f88aa3eba641c3b9062e0c743e98c830e361402641c06519c61c6c2658cdb041a1dac34cc6990b1131fe01280170af215dc17b4bfb9be60c746f34bf3862e1f4a5e8c025002e)) (q (ReplayFast.packedGroup 6 0x3c7a855c1271c8519563538655064542a607a8080a14f15c478f4ecd8ade3b327dbc56f1afd153e2a784be8d0b3edc34250a5832e0664025813ca14709ec65a50a188362b6284fc41514394276297909b88ba168235cc57b0d720d0284cc3a706b5425e1388546a12b1a040af907aa1271a042164e6f8766103473786eea0fb41f4027819a8d871a543615091824e1ef2847c3dd0ad542361d38358a1171b8435884d4a10f129c8435089824e1e6a37fc4170dfd421e18784e6a10b11742044deb861e37aa04cc4a709e60262841c3eb0cc619d2840c40f1e113e962be8fa4a0ff0d0c1b24eb98afa3ae27d2cfa50ddd41f60cb819b01de02f283dc3d51c0d41e600e803105e514361a1850ca0e741cc8295077881e104c20b888ea0eb15f42bd8a84a0e7104420a8aeaa0e30ee4837c2711f8941a6138823ca0b72a642068a76a0b33b142024c3398662894528840d147d30ce82c8c330832286282cca1d082628da82bca81082629ba829c8b9112e10344554fc39f861b82828c3b70772285a825c3a720870ea42d05041894a14c4284503d876e1512819c56d0dd940be1da83c0a04b023c046819a99b7395466d501f8dd61a047035017876e1bd2800c2c506b13fe613889a09fef0ed41b24feb83be0a1a6fbc12b1bed1f463e8902a9fd30fac33986c69fc3077c70a4a9f8af615f454f4fd7876e3f127dec2c506b938461eb84028f43384436d85590f413eee2aa8d3c9f73012c05c4fb1823e3eba7d5c1ad02f93e9e0f281e31281378e0f28de29f0307940f189469eff079449f4f738d3a12f27a5c1e11afd3cbe0ef89a28fa315543e84f25a0d20a326f1c5731bc53c8e2b985ae8e8f1c043a386a69e3f39143804f1b824e0fb277dc62b1df53c261ea8e7c9e03397c77dc555050d1bfe09386fe9df3086412e4edd881e2a4a766c1e51afd3b2607780b89d5741641f84da99b521a9a2d5c27b0afe16aa751c57b14053a86833828c9cfb15c48174e6b824e2052733c30f08050da61b4855d097938f62bd85849c3f079470ac27b050d37de70f858e9bd714bc2734de39f76163a5dfc09f177e1bc26f0c40f1bbf04ac37f4ddd809a02ea6e8d0670515313e20786ff8dfe313a6e0c6f10c4a0a2433b855b07dd36a633b83f0988b31141f74da19f720fc26ccc2cb074a0d626bfc4a31e251d2625187489af306b41284d719ae22b9420f88b49ae3106420e88909adf399c2184d6b8542324a6aec69d0e01356e2b6856f14a9353e7b284969a9b057c7ca47f1805e007c09e46b98fe21ae26a2c127051134de1ef80328b0f049c2c34d2b8d561b0a693ce6b1e7d34962b9903897d70fbc2a7c6770d4d14365f5854d0a9e14343a1843097d71bac7d8868117d5348e2b284029a37044c0b64c4f8b061b6c3118671189d1f463e8858899ef16bc36986db1cbe33dc2c24d1789424122688cfb907dd33fe35b8cfb8d8a1512357c57f0d5d33c62518bc899b73ab42054cb387c215aa655c01f03e5329e0118230993f09d412f4c938aea16721e8c3d10b113246095858f1f6218ac2ac82888d5f1abc35c4c878ada15c451f4c398ade30e2641c1d1046131fe118802d02d5314e086813e989f0fb4622c55b051130e62518fb08ddb1bb42c44c33881a103c5124bfd881e1044431477581ca1dd23b3c4530ecd1f3e2c887ce8f9703943e54bfb81c23bea14bc0e5052d00fe01f8ea28e2b15e438a46d7872a1b5a368c0370da1175601e85d497e703cc80b4bf181e63c7a35fc0d90d7d2fb62908faa8b47134c2d14beb8aae10c25e8c3b709091bce0dd86f2979713c42c54bc983c612f25dfc66506d12ef60f08fd4977700b400d81f2973f042c00d802f05ee323c17a42cd859a3d6a5b2c00d05fd238e254852109991fee7fc85188fd3038c2d147e78b6e01c23b2c3a90a2a15022d1c7650b451f7e1ee847508051f7623a8f9a8d331a646498d368f5700dc3d54439823610e23edc0ed1ee507c60e581f08fb30f6421f47d38ad60b2425880328f83137c3cf47ab81b23fac03747778eee1eac46d81e311c51eae0ef81e111e51dde46288d503ca231a392c1d304091c2e02780b883173a7c17f41318af61284392858480af134c3d5402580c60c5c641813100ae009418e831b1a521f4c031806500ae04c46418025063a344c18b831b1a52062c68c820f1c2a34ac2488d0702ae1c1a012c06300c2047c18b8bef06322fb45f88cfb0eee062c5dd8be7004a3fd4031806117de2cbc248848d17c21f6c0ac817b17c61c0c11d82a50e151ede22c819c8e67061405d406b87aa01aa37dc11f20bd09467f4848a849710ec0b641af8342092a069c0db035d01ae33883ea80af0c5c069813100d60c6c18e82511b52320c02b849d0df60ae46f046fb80ca37140a687e684a3034c23782508d3305ec0ba8c8684a30c5c63f805719f636a46fb40d39c2a034c0358c83029a1c6c39741459c2a1c6a069c31701a603341e7806b02620c6c18e831700ce018c627840908ba325c34c80651b8a2f4466d406b9906047c0358d33004b0c5c0128017028a325c179414580ce018c2048c8f08ba1c6c3ee840d08261ff2035cc830262047c18b806100d60e2c1c88c4d0e66312a035c14500c2320c03586fb1816015c0d0806500c230a408282ad186a098c125c0e71d0905160308c830296) (ReplayFast.packedGroup 6 0x361c0ae87fc9b1b054c61a4d879836054c5f14d05812a326c6828c11063a3632682c2371a0a0c746c3515b841e001a8acc02d026d455e01b80a0a2ab3c2c09b4f839c823e0a8a9c2a3033145461d3843b0ef9453e1d3877ca29b0764115461d8c3a09ca8a5c21100dd45262fb81b4a28f0afc1c88300a28b00dc0385143873a40028a0c44f093944fe04f884ca277006c89d513d84fe0a720fac05500660b6c0fa513b805e0bd287ac031005e43d279bc0e91e6d44e625384f1099907de0e88202808b011409e400d801a004c0fb513787ae10127a4c3191e914236162908c9a1b14846864f4586a63d1289ac3bf09353eee22487dc8f431e842a88fba8f431e842c241f580aa07d2899c5a108ea44c61d38356a25f15a4202512ba256211c2078844a25b279c4f78411109944ae20e841713c144a623081670bce1a32893c523192508762a2821d097544961aa843c8db30f8420344bd89461a9435a86d9097933fe67f8506a2470154652512188ea4282734ce6908591fa613187e8831f06440c745cd80b2173288fc4e31ead3dde01c810702ea03840b38f7700e144761c882bf05fd42f6083819f02cd2fee23f81a317f53bce089824a9d030aac2ce4d0d895214623ecc4490fb133ee1dc8cfa98e719c432947fd82a234323fcc0e300e51fde2de80708feb0cec28b47c58a2a0d623ddc12b20c51ea613e829c8f1709fc148476188ae396a3afc2990ec11c6e033806307ba11d42054025804a1d7a36cd0bd03b6086412b40258db21e2c01287c50e361ff43dd84f30fea1fdc3fc84a31de615f43d447f78db214ec63947bb8db2019c032911f09d51c6e01287c50db2019c032871b09ea117474084ea8db31b643fe87f7004a1f143c58fd10fea12840f18bc90d5218ac75887baa23715ec8114c73a23a446c36cc7f70af6161436c862d0f5231cc148827f0f75446e01287c500ca019c27684f30fea13bc24f87a90afa446a88fc06700c6337288ec7fd21361c6a88dcef30f151f2e1c587ca8e8b052c3a2403f81ba00fa602c4471809439e22690e6997b14a465e4d5b8ae6356a75fc1751d7d3bfe0a78efe999f083466740078bfe16f4037800703fd3dd60a887cb063617840a38011000a3dd288cc0870fc136862b88da08f6715bc2d747b184ea03521e2c3c50f61160e237849a878b0ec43d9911908de3af41e28a750a82160c551858b09be2a1e204840310e70f8475645839d7a14bc439841f0a8a1b1436386710dba160c394855307d62a1a88bc04500f90f161e2846f222d44661d18ebc9f873f0c2c251179e8e15041878408a22b04ac75947b18f623af2889c05305e51ec63d8859f0935444607e8eaea21f39d4730ce611d652a7e0de80d48f630abc3d8434f869e10f23d8c7b10f6606f406a847110e6168429f83a3153e12522f5c3d5024a0fb42f58e74953f113c543858d1546105c54f902a9a3f33b461f814d1a3d4436118825ca21702b464f5109809201fa82dc5191c2613ba7bbc5e70b71373615181bb1eed36261ea83ee94ef29dc82d4cbd895a07a42664ca9833a06640868fec986f088411e4c0588d23e6a5b1cb63180a30dc5ed4ca5812632f264dcc9b1b9a32a411c8d909937326c11a823b1949326e64d82371b11439e0b490e6a20f088414d50f98952133402a90f89f0f00b47c34cbd858a00ca5f7cbef19aa2f7c0a88cbc9a0f263c0fd8b0897df44145f781571a0d44160a5814d1815415e282822485a30b441ab4d3780c6045c69b4a77a0ae106453b4c878ae6321a877c3ab0629392622683e502d2392484684429c931134877843f06b205a47244a7794d629bc2078a76a20700ec14b5101807201c2618c10503423a12609c2c30f451f266188c130f9235f287fc1df042543f60ef8eb0a1f7045c2b550f98952147476084cc9e0f013c78350a187ba43ba618d0f918610f261d083c8a0e741cc445841d15a541ce20b840f111d37f602e8dfca0a741cc82990a1161943e6108820b184143de6208dd9041e36e282dd05b151130c66d387c9186143d614282c8a1e7014c09e50f188a6324a785c10f1e151bd62b886f4a1df113421e50ed84fa09ec53150eb8ad6045420350e9934e07ec5924767815a06620dcc1b901aa02b43b350e787ca10fa872c4530b39438e15280ad04ea096a870c1bb20753c960f28f24a1bf437c20984171085437e4e7841f1089437675684068f5708ec3d550db8946141a86cc52f1d79435e23784530b1a0abc24b5093a1261baa6bfc5311afd0f0e1e183bd01a943568148a92a187115c1fc509984f6430a66dd09919b5430e86183f884f309e43de4fbb9f7612f2869c40f2065434649483baa19f103c866c56f0dd9432e3409004a19311e42d04d7f8ade16bc3758d7f0d8a1aac2a382352179431e33c83ee9c031aa43048e009e1f3c3c34f50c58b1613d452640b5816a1eda861c11f0f79351613d8d449eff078c7bf50c182be065a3eac40d0fa919560368655030109461db8250a17f053468c50bd8946142285cc1e3217142ee0f08824a17338548339002a16f079469ecd3d200542d63698e5f0d3a3f1e7e382868fab0ee43ea50b381ea067267dc6bb19f51d1e1ea87469c8b39145de4f4b8ade3d2a858c4a50afe14c426ac1fb09a942be23c830b08111d0e3a18506a15b0c2c2a04f1f8ade)))) (q (q (ReplayFast.packedGroup 6 0xcdc63751e181f201f40238c5b04163a2c63051df80c203dc06a51dd8a8644aa8edc54318c147661568c62865f0cbc63751d789c631ba8eac0e500e5474e18c8c6aa3a30e6418151cf9cf6316a8e6c2bf18ca472e19480809be702246f94e9b8416083c6378c5b1772150c74d8c68a39303ac135820f0636168a8a1c36d228541de83b8c62a38f084462d51c5863a31aa8e1c59f1efa44b62a18c70a257167c63850779ee2315c0cf9073855e3162719c01f1c653eb67d687a8a0a70c9c3e04ea7854a02b40ce4d0ba0a632de8399077083e10644514c81882e1074583477399021dca63cc3fb03a531d60aa815b02ba32da470c0e11d4d08e64708239046a31e2470cc75046e342a46dd12b2259203640691c311c2049c46d51c3824604944da480d908a2034095883c967f3bc459f4eef8aee3bba8e0c05505f140d606c9034a37f012c09f4ef1809e15dc2bc8ef0a337014c09f4ef1858a466a5a2c5770af200747784b2d968a04c45965195809e46528dec01105fd46ee6ce8db9041a3102493d1b70ad523d640e8927024e23d2781c11902d53a2e07b80809c370dc4219914e9a6b113481b4cc5876e122a39cc12b0f790fb61ea812507d9186e3c487390f061e5c1a1861a99831a64660461b81260234047861b198a34d40bd8c849a5b0234047845722a53316049808d011e186c6624cb584fa32d265fc08d01223c0a3a1c3430e8610aa140c52505011d262b78748991714ac70d4793812602443c94c899d1632fa616cc891a5a05e46644c119d3e4472607c17919152f165e28c0f178208d45e34c0f846e08e460841b182ee06c25e2cbc5181e08ec61651b987ba11128dbc031236b00bc1424ca784ba329c76c51b38122024c7a051ad84ba469e07880baa34b11d42d046c98ada1b228c9c5770af23c645c94d95968e36545d8518f91720edc44f4e73863639ca7d3c84f1e5f21ac095881086a30d4428b4e73a34a2e926cac31b17492da60fb91868f9f00a40488019011a1f3c00a4b3381ca038c5cb4201838608341004b318afa39ca597d02913fd23b64aa8a4b03c226e239acfa71e5e27b2395c5770aea13ea303c6470cf504c62ba813102b2181c14c8b688c0f181c07a8e368c0f04c40ad8b3b05722d1c0a78b2f0c0e105c6ca841f083a056408f85770af2158439587410e6a100c78c832700aa25ec50c81e316691cd62bc873511da28dc2348a351a362cc40b08a0c8e6b15e439a8593024646a4491472b8aee15e45998b07131e28dc0f191ac8c0f056c0ac811f0aee15d42bc918f234e464c4cb8a3f1622078c39581b70c0e0ae471b91ad966a07bc02a81f30062072c19e82f89c6f012471b472b8b261654395819ca34f047c599518fa34e463a599c1bb1b9a1cae77a8b328c0f2e845b48b3b036e38ba098c1310aea218c2bb88bf1b2e20ea098c7350aea15e4098885717fa1c3c8d6885a826315e43958131115a20ba098c40f0e5646cc3038131116d46ce6ca873523591cae39a85770af21cac452840f235a22d28d8cedf223946be22e8e6ca35b164c8d451ab8376125a8d4cebd22230b3c888903aa34f15d420b8127024a23e28d2c05523292e7613582631739468e0e191a184c607fa8cfc161143546761c58e2d9c5a44728cdc37505f146661be8f848ea7037c88e83630ea5465e2e180a2925f24bc0958b0ca32b15dc2bc8f04a32715d4208812714a1464643181e5117d463e2ba8579147e22ac091892aa31b24ac09388f88e6b047c2c985950af2409439a518b904224ac208892e9b2b15846ca518984fa088414f518789d213bc1878500a30b115489344d58afe13528c1ceb721fd460634a8620a2ff12bc82ec53b0a31181e4198607116a15bc42d887f03c6417225ec26d09793d7e2bc82a51ebd45f60f09002a2f307943d051778ef613ba830c52f1e59367e60c831d1b3d3cae00e8f2a8183012c0604eb580a63eba6f5c031040522b60f187a08c0f20cc8bc86070b1622e2303cdeb05be45e4253852705d2228c67181db20ee162436d86e10ce2181c2d888ad0426151c0fc8eb49bd745f445c917720c245e4253856d0b5e1b146f58546a2ef226444783b520c245dc2a5517da2f2162a830c83322f209c4423852919c6076c42d90610db6188c758887ea0c3162c45c906110dd45ee29484cc915b15dc13888471c9e386c22a844b1032228c45683d507da04ac42d517989e222e42b68eb910dd45de2d882fb10b545d61d7900aa2e714ec2d05171875e0e9c7bc4dad8a7613a260ec3dd05a11e2e0fd878a924b36b44928c1c9b5b36b4107820d1b2536b66c182111b5945be24081b29b0f016407182611dd116662cb8599033118766c382110c3945b62bc84490b3945ae223845302d945a62cb859b04b5459e0268fc09ca73ebc0298e529e1f0f5425184bb06863c3a8b2c05320bd458602981369a6315c42b98856990345846988c80a2c70434088843ea2c305ec6404c7d82f605d463e45a38732168a8afc0d900e537666ce8dd9041636e266ac49501fa125a663c5710b5d32366468c5c998331ac663817719a932366608177199532066468175190134c60bc8d30a2bb26a44ae81e5128d452e0ef81e114a936366c68a0103be271a6c6c1e303c226ba6c3c03b2295346601d807097cf2f9c0ae81511a312f9e6c68be68ffb) (q (ReplayFast.packedGroup 6 0x694043800718ca016c1338c6123ea0cb42e98651065e0ea41d18c6718d20dbe15f91d305fd0cbe63091f500ba31540d28267010e016c19685d30c86318c02b8c710b3e31b402e8c5500ae31c40d2802f169a119c23284270852319c1af83570a1e0abc1538c590b3a12041b78c68865b015c638800718ca0e5c08ec59f18d9015e02b91f52421015e0038c65073209ac62e84d300ba31540d2808700b6099c2e885d31cfe19448ec8c611d36015a003c05d18aa318c00381a120e5001e1978c5d18c60d3402e8c5518c60cb45dc811d099e099c08191f5041e0abc62c81511e2a001a197d1d702390cb608e830f065e017419683e108090cbe02e91ee86033b6462f411d805e0c0418a864f0602017462a8021004e14e4636811d0342316480591dd18c10476017811d177247cc197838f18e2414c637411d805e0c0408e453987c2017422e8404865f00bc1808315062e017462a826702060cbc7548e850bc2000c3fb432f80ba3fea180c05d18aa099c081838707560e941cf8c6d18ce31a40d4808b23e63a1462a91ed1ff62ee208ec32f0629015e3f6805681cf1b5c2e4405d804e008407380d500ba31647be830118e2479c8ed405d860231c408e811318ae067c348830118e2196c013802101ce035406b826b18ba01740438267005a17443498df30a72176462f46918d22319407386d7899e47f2348c30118e2196c013802101ce035406b826b18ba044c62b808704ce134c1cc869118b2067c00587ee8d23035c8f28f7d23a6168c5dc465b84d63174180921318e10c060178113022a045c0738027004203545a6826b18ba31bc26d8c7901ae017462b808704ce15ac2cf8c6d034e3ba4348830118ce14449064301834e10a423340e784d6317402e811318ae021c1338027019e0e1c07383010cb631949098c711e8e0ebc1d4899d18d1196e180826b18ba039c8098c5f070e033c02e811318ae021c13383ab074a0eb46368c6718e2069c21485d30cb61b5c8e684ed9772083c908434d855a3182180c26b18ba039c8098c5f0226315c08b830118ca0eac1d283ad18da11146338c71034e10a4282834d133d0c062768c6904d63174073901318be0e1c02e811318ae021c133830118e20ebc1d4899d98da319c0d391d31dc10c060e383870226315c133805709a6180c6f98651034e0c0463682bf074e319a276c0e72026317c1c380cf04d631740898c5704ce009c1cf8f47074231946388c6d09a6069c6f940e784d63174089811723e6447c6348c7107420e74222921301ce2ee407180e118c20ac462c40e798ae47cc634839d18ce0e846368429073e31c48f28c5901ce31844ce920309d9267662e91f318d20e7c63284d31339404e83b838704d6317402e811318ae021c13385d10c96174c73f8e9f0cb6404c638920f074a0e746328c6909a60c04009805724273a6c908d1d918c10c061c391d30601483e0898c57010e099c1c3826b18ba01742e9865b202600b4118834d98ce31c41c3808704ce01742e9865b0c963a7c2818bed069a10a463683ab0742319463484d3057e0c041da8348869b0e1c017801b069a0d2c15f836118ca0bd41938c6ea0270e1c01683ad075e0ea46328c6d18ce10a415f9012a41b0d7c1ac844b087d31e65a6920d18da0e4c6338c790ad548365a6840118ca48341c88c66a41b1504905c5110ad5447e010802701ae47cc06a83a318d1047608a811307360e64636811d18c9404e2ec834c84cf099c135c02d0405099e62e826318c2009c135802101aa099c62f802d04ea08aa135cc5d04d631c41338c5f005a14f411845138a2615aa63cc3a90a22404a0eacb4d18f231b40ea8c6b03a2007488f8c7118be033c1d2830b18ce147c282920b00fa2ee2905c47d063e3af457446c1871e0e641ca8c6918ca319c04986c0a413083c3fc520787760d847159205884e1182901c33701fe02028f0c0e102ba01c282bc26920ad446607c8080865b0b0c877832d23ae3172196c3ab080231541fd90ef169a0cb463491e123e631bc26f86e718e209ac88c8fe518ad47861968c69071e4782196c401065a478663887c118dd0cb68f28c5918aa06848f0832ca4030c7c63551f381ca03a48f951ff803e01f28fecf5718dd47ee2f08146a3f3076411851f786da0f2a8fac0e701c647ce62c91e5177147c62718204a3df31548f6d1e518b2054c63551eb873231c2181c5e30ca20c0a121c24304ed38ce07285cc8dbf09a4638826118c238cc36f51e983ee317a8f3c0fb1e9d479663780f51c5d3a0e74180728dbf03dc5dc80fb18b203fc63486df18ba479c8f28204a3cf03dc5dc80ff18d203ec62c86df18ba47a463291e7040947a607d8c5901ee2ee407f8c6901ae3dd28f3c0d701ee2ee407f8c6901f6316436f8c5d006205440d080cf169a0c5418b8c7918d6346463684830b6e1a2c23251e5969a0e2c1c68c6518f231b236fc08904ce083436f91e3871a0e3c895d12b18d9187613082350c393f8e0d481a718aa3dc462b4e3389c231ba327cc690bff0cac63745d98a0608c2196c0f906661764632839f0bfe193c267832d1c6631ba2ffc0610bfe17847548fe3202b023c06a464f8f5e3bb462d45d9866603e413584d30732193c80a830518ce0af41ce836d00921762327c64d0c9e178473f8ea9001f003c0ff51e1a3c2) (ReplayFast.packedGroup 6 0xbfc06280708097066402581968aa7088482044ed8a4a35aa259c141206d11967cc8e7482db04340b6436f81de0d7e02580ba869b147412e83a90efd0d2e2918802865f0cbc1a58c03041a359a1a5c21104163002197cd6117fe083c6af432d808e01fa195c22706550c0610c829a844f3af41138301065715f4545430588de0c3c54343018a7e0c042be846f1fea1e9c5368a9f22690c061808451089e14bc2b68f2d076a2bcc2099032860314fc297857d0aa611bc39487a70f4a29fc2098a9f09320ec47f48544844f15ec2be8a8e843b04947d141d5805e007c09b416b82d624840918a3482d7049409388ee82c7024c1d380d4828f347c0a38cbb02b62fa20a3c155029e2f6a08ec4b31da1046629583ca8203128410e40e78a621512037c52f1a19019e3128fe080570dd47de400f81d23d52005c04f1949001e6858cec800b148c7bc4003800a31740338c550006002c73d8c5b0dbe47a2002cc630006098c1a640038016000c003800523c63df2003c0e718c217445dc820f000e3172002c0030ba2039c005810100de319c62c802b18ca019c62a8bb90232317400285b70bb63a442ff8fcd099e003c0a3406f872a0e4c895400598b2046462e806718aa17445dc815101ce002c0808c61000600ac63280d700de001471284cf23f6456a08cd1cf00ce31542e88bb902a2039c630800b01ae046430e8c5e8233000c0158c6523ae0822003c0e718c2000c2e88bb9000e471a073c003001603fc3608c6918e20e3408e402b87320e5c895400783920814637878f09c247ac632400380063174003806718aa002c06b85d11772081c73d8c5b0422318463780ff01f6138c6348c591eea3192003c06718aa17445dc800702a241cc631400780ce3154073802b01ce019c62a81a918da000c62e8007023231848e1800a81cf000c62e80070016035c2e88bb900b23a4c01d91ce800f002c0038b4d0112022c0438c5f18ce315c0e8816b0456320c0b88525086a3a04753400380ce17445dc8ffb00ce315400580d70ba22ee402c8b4b000616dc2de82270bee31640d088e10c8a021c7e5400381ce002c06b85d1177201bc0ea800302c5089e1578c6283ab002c0338c55034231647be80d70ba22ee4900807682c74764630806718aa17446fe8bb88233019c62a800b01f631640d080d70ba22ee402c8dfa81cf17442764067800e3ab2005c00b18d20754632835f2421002e18281d518ca002c2678e248057068462c400b8656319c63881d518ca0e7c033832d01ce3b6462f8505005631740e3800b2422098c2e88bb9041e001c2fd85fd1d2e195c11383cb06c20d2c21381630231039e0ea8c65073e002c03392110056317413185d11772083c8fa80e71be60c02073d2110056317413191f50656319c04585d11772002c0ea8c65073e083c0738c6f099e0cbc635432d83aa17fc632432b83aa31941cf864f18dd002e195800b18d10cae1968c6d03aa3194033838f071231c463380931c7d002e0ea8c6500ce002c63883950655002e1968c6d03aa3194033800b1c7d0cb60ea8c6500ce0e341c98c6906573a6463342b3873a193a0eac5d1177247140ea8c69242200ac62e82630ba22ee410791f50b460aca0eac2fd242200ac62e82630ba22ee410791f523920dbc18d838b18e20cac62f809101aa018c62a832d0dfa0752195c02b18ba17445dc9211239231c417e836f06560cb462a8f4f011e315c0d3811c865b06a408e432b80563174044838b0ba22ee418d921104c6083c8fa81d580b23ca2015c065242217445dc81d518d23a64633802b18ca0cb410891ce805707546348065073e03540158c6f09c60cac7ad432d83aa31a403292110ba22ee42328c6d07423b6406a8c5f060a31c428285a9062e0cb462d90190f261da22d4c5d1177247143aa44658ba22ee48e2839101160754634921123ea17445dc830518e209947f185a90b9a133c01d901918b50756637921103aa138489641d583aa3194908826d23b60814232873a83ab075427183ad0e75196e2958e4e8c9f0cc48fb4643863647522fcd1b100e5079e10681c3007647540f385f90b7d080610085d380763a0a2e8c53918dd172619b91188a73012419a807e86df319462e826300be47cc1c3854318e20ea41d78c6718da022c15f91d306dd119663883a918ce0ebc63691d3057e022c02f91f3070e074462f826106df3f8c74641d583aa47c21afc2c318de150c8298c70865f0c74632839f1ead0cb601d826523ea168c0398c5d0b6e01943058fdb06010c1629782b387622d2c796426b8586414a133c0ff056614ac13b411b879611441e7411982e2315a02ec1a3201d015e07f8eae8017001c01480190056024c6338c6f0722319426f832b0f45001e5a6802f000e319402b8c570232046c005838707320e5c1c88c7118da319c21d920b06bd002e0058c710a720472005d211000e31941358c5d09a614e4636830500ba31541338021004e3a6c00581a118b247947718bb9239231a2182c021004e035c8f980d5074231a2006c5150461002e005800d0609015e196805718e2017462a8087000e31941338021004e447c19780d523be03ec07f8bb918b231a40a8838b0fc10cbe02b8c7100ba31540d28087000e319402d8267070e0ea41d185d318ce31a4328836e865b015c638805d18aa))) (q (q (ReplayFast.packedGroup 6 0xbfa774c42702cd3b962948f5e9dc70a9405b852b04bd3b86152852921e1030e06180709db73cec63241478942411a031c06300c2008400b8c97027a051a768c4a121153b2e2578ebf8a7613ba75bc21118511d9e0db87669d5f15bc68b4ea78af615f44b64ea195da406c4ea4e9ba29a147274cc27f04fa27fa726ce4d0529375e18a8406991312b40e484cc91db0d8c35f47358e6a23b2616cc2d191131ee2828dd6985b30b40bd817518f53a362c984949d0f185c61b4e8582e2064a741c2a104bd3216042808b190910de2b582d1886e0e9c168430386063aa202ec48100b924a61c48363077624a405246e9810e1ba21f2c3e507c600ca740c03d02f23fba3a1c4a50a621d0a73fc3811f0939de02681f29ceb149425a82290a3139c60aa8d6c9bef15cc6fb47c587521f1271dc0871d9501761c480e900ba3c5a3f4c31b0fd1353e2bc8f4c89d3353c71d41d383a613a2734c1e50241399e1ee84049ccb064c0ce844d02e1022604482610c95398607f83ce9c931cec4f0496f92d225bc20789649c8b0d1c76d911c9c273adc10b4da99b5212ea706c3a90ef9380e4718dfd85be13fa3c0c4a10fc1119609181ad08c905f60b0817d222a11fc86586208cf319e43c045eb835a17aa641cc830b1517ae20885ea9bf737ec6fe909f146d37ee429885b081a215a641c3d71f5e320c6fd81d5064e43ba6fdc3d71bf537f620d8411143137ee72984049be710442068814862b0b0c63683149b5b0edc2a54cf78ada33da6c3c53b1ef1338e2798ce29acf12a42b54d61921a048c43b4bcf82a62f3a6afc02f003e04fa6a7d0ef19b905f60b0812b02f928360b083d51cd244f2450c05509963c620b5c16b114204ac42c490f941a243c4284a0d824604945064d3d9a7a46340928123147d34f645588210256218a62fcc5f20bd347e13e90909a2b09f40f18d3c9a2304ac6924d098ae215cc4a8417d9cc205f2487cd09121e049c4094d098256048c43d4cc7864e133265dc3dd08ea31da641ce53080d31e61ee8c779f363db42024c5f980a11a46a746cf87ba11d48d28fbb18be3db420586cf0a763662638c5630ad247e2637c41913ed31b623c8ff28363067c0d84845895e2112348c19f0d2131ae0448d8697d300b45f44c698546442a1a3c391068d089e23d822698cf12bc6d64c6581b24512631c03722bd31860ba90bc8edb11443b64c5f88923e721b7c18d06dd31760c1816c98b703cc8cc4c59820a3bfa327c0e10c9d315e150910c97d3006c7244bdb829e44125d7ce870e7d2d2e0f781f3039645a252dc0ef1f09295e2b685731491294e1928f328e6703bc3994a4f80a239c20d8c0db0361291e11b9156947b0e748fb4a3185521672511c5151f25284e231868b0be128162b686d2937b15b44adc6d50b5e1a9436d85850aa212ea47bc47508921f7c6cc8f9c90c319d429785b1207912162d783b90d2e3cb484e84848f2f14bc2b68f2c8f2b399c85684028cab19543ca8a4f0f2e296c20e88608f2f19545ed8a231fa216cc502895b14a6295c2bf856f207e2fa232ac6552066296a35dc1b70575195650988f7175e116415186551fa216cc5298a5712b615bc649852b1c8a26f232ac861142623dc5d78a230caa28f43ca8a4f077215d422c82a30d76194c34b83230916055c6d046bb8f2a293c35d8efd14a519563ca8a4f14460ee44308a1311ee2ebc22c82a305d2294c4ad86550f2e324a3c5c57f0f15284e3ca8a4f169628f45098a31076e331c62b4a13969628f43ca8a4f18b21a5c36d8c5b08ba16845028a131c06296c43081ad091617ac1dc8a47144611cc2d9854098b7316434b8795149e39dc4304c599696331c51e4b4b975e31641748b4a98b31e545278baf05ba288c1dc8697091606b44304baf8f2a293c51883b7175e315e34b86c5090a315622e8c038b4214bc81e4baf8f2a293c51883b70b5e2d2c2b68a5b1fa20f1c5d74be98f16284a5edc795149e106c4304bb98c2a09025a6cf6b080d2d2e3d98a5295e7114c1518ee4951f0584849479588de1e52545c52b1ebd29fe7ff8584933f114c732442d87aa1e04216899d823e430210ec5710439248622991aa8f2f14ac4de44d589421352396c5770e591e563cb87951242335424a8eaf0b412486430844f08a623dc51e8125088e291c1ea85711a2123d609583f082fb04ac0be48ef83ca3502470c0d508ee3d42425c09f1c1a0902422c53b1ef2147c2928e12900715bc2b88ad48fef15d460e856a896312bc25882308ba3045414242398ba208e463b47ef8fbe09ac8d247ed9d423f523f0c1e31d422f220a8cd691a1e054461047a78246390a3c7c5711f451da61eb8faf00a60bd416187559d8a101a39dc73b0ed21e3c3aa4301860214623c7c4110f1d1e9623a83dd1f511e8e36387938d4613523c7c84309ee13d44248823109620fc6c5883c8ed31cec4e7893d0eaa13dc27a89e313ca270c250857f03f621144da81e3179209ec34f86a90c5a18ac14a814f05151d5623d88da8e77103420d88448dfb15cc85a46df83ca1a843118fc68daf3acc83387008d830e2c7ba469382b23cda348c1571eed193e0ab8ebe8c3b1384103460788e217fe29f85a08ba3025411c8d09047634522d4c8f50b520494095885e8b53229c0918a3a8b470e5c23f82ff0c0e1082062c6490b72) (ReplayFast.packedGroup 6 0x114c72d4499824e3c321dec3bd09312bce6ee825a89d330fc67681571ae912ae25584e895df12dc7854aed916a103c4524ae9888e1672572c01b01792b863ec83a7096711242594adda1423db48dc4ad59efe254a557c1b7032d2ab62bc856a95570a8412e4aa584ae39dc12d4a9f803602cc7324a71a2ca0bd252ec53f01a91d761ef875c949f076c77c4a1f87aa431c7594a0988a212723f0c1bb1f421f84490498383b208ba48dc56f209122467008bbc8ec3128c7b9863a8b0f15e43b0417d94ba161c448856f02fa214c13d858f0c560a1c0f1882a82fb260c52e8587112205f448d858b0fde15bc375858f0c6e18ac89e9065233d246e5278a08912322443d38a1e8b0f05f42c3891a94bb05f4538856f11f6219c4fb8a5d024640e2539c16114b9260e54f856f14e6163c31589bd112e2894091828d03c6260a54fc17d12362bbc50f8891024633da53ac5231a9d29ce0be891d137a246a527cd611c8527562278c5e93a30edc796498188f20352486c4571f6a0fe41ed891887b309f485b4373885239120bec17d07ae0f640be84571302454c4868373026605c423a8f71080926060be890d06e606dc22b85790cb6416423c897f802a03521ecc17d121a0a8c22b8579070616721b9c2a308ae15e42ce8523204a0f641c183730336067489081b702e23f7c2b584b712fb03544b8c4790bfd0f6615184570af216741ec83db070624660b8819a921b22340be450fa242143c8d248e185320aea238c17122a506e623881b8911b115c3b4472fa1ea0bd21a9c3530e5d151e1528546902b1aac73540bf81e202fa00bc0172029200e00b8a4e8fc3005c57947d3802e23820b1c01702c5002e00b800a8f8f005c8914057802e015a3d8c0171f3d07d600b81f48f0b005c3d8476f802e2a7a3b5c01722e91d7e00b8ca48787005c1e141b9802e06e23aec0170fa51d6600b8ed88e9b005c8054749802e3e2238bc0171c7d035600b80d4877f005c1df4033802e00ca35bc6b70d591aae095812510a512f623a874882fb05f4178844b19761c5c0be82f108961a5c11e84bd10061d3437586370d56469489087dd0a5e0cec0af90db0f5219523a6c4bd1006275457682210b1e185c4c0906903be287a3a4c2a307ba168422690e72242324c756850f1b32102a031c0170de6015c0314717897a05f43a682f10e2e11d422587490cb61d623a4c44b0ac23ea421e85a10e922bc23acc9d908960f743d2843d15e20cec1108c388e9314bc3a447178eb21c5a3a4c33b0e911c5e40187168eb30f440be474d95aa2bbc50f86ff11211a5e2958d6a8bd73ecc232c6970d8a0092180c3fb22990b3e257905a82fb0bc440182cf02fa2a9456a888b14322b441808e69139d0c062ba82a10a56322c704891508ca2b4a11ec2a308b2449a10ec53b060105f610e880305e20b3c11e85eb02fa286c4e8888d04fa049c0f2828b0c4e1a9430a8fd515be25f46788bc920d22b8424f82190e3f148c82e417d87aa200c17882cf043a08f42f580150e3e1d440be874c8ea3114439ec01723511c7e1518459224e435c38f827f0e7a1bc42c786770c561d448448e1f10851d464d8901b0ca91cf650e897f21722ba238fc9f714de32d443345eb95ba224438f891b0bd62b9422880170f8e46a238fc2a30e3e29c2391c61520d11c7e13f8459224e3a8211ecaab139628247668aaf0a4621dc7668aaf024e079438f828d0fda25c424f8627155a09c430a853b047a086428c471f8fc225c210ec2cf0aea0bc4645873d0e4615d4645852b054238241ea874d100605f638f821d13ee05f4537474d91d624646f98815024e1e3a10ec3d5043a1c7c433473d8aea322c4868a090e7209ec52e472f8a46361a391ca1b1a22245a38fc1611e611c6e38d9002897b2aac5048d9712e10b3e39182cf097a28946cb8982897b200c17882cf097a286c6cb897c8e2f342c37645879196365c47544bd8daa1a9425e902913821e144fb44bda05227dc25e8a77219912f629582a10daa0f542c3857b0e3e29d475e852f0979161e2c38866859f0bc44018aef059e15f453842cf859e14bc38b472395aa2b6450c88ad12f5151e29580b704b912f62d884bd0a8d1c7e5398d870a760cec84d8e16859f1cdc7968ae507621144167471b9d0e1aa238bc7371d7a2b9235dc01701aa1ec435d471386863c3c84e87488e1f14c43a44707895e14ec28f47039f9a1f7a367c4ff0a650f9600b83e5224a00ca1e8c44707a118062b580171ded0f4600b876f22220f42284c447207511ae23a8e6687a311ac2d0414588de45ca037c21900dd04e622486ce819b14942ce40658b4214bc14d85590a11005e6998145002e1dac3a68707192e1c6c3ac875d0b0e15f43a8406385461802012cc5517a1005e14c801680471074819401780c634cc00b8025192e1c3c38f872f081e377c381844d0e463e943894017992e005a010c20b166d005e7fa845d004634cc38d80cd037e005c381871f0e2e1c4c5068722802f008400b81390ebd008e39e82af004501861e8848680470194030802305621f2239ec2a30042429438d817083db077c0904023802e008c0f682a1002e008c7bd873c97b3337c5ec820d19b13c5e2be8fc29e2b15e4227859c97cf42fc6734be397ca082c5f147fd865e2f9c0ae81530ffa082c5f24eff8716)) (q (ReplayFast.packedGroup 6 0x40a43dd90d313fd2ee681490d3120529b620780248f7704ac67b401f8f7602fc81488e3003e13cc50b8cf70256446c4834a17a0ea408a3ddd02911c6007c279911b140510de09590c70f75007e2c088e309fe02fc72c90790aee007c1428436803f007c05fc2e3017d271607b825e817f02fc2948729206640a47aa82a10ada285c1db89c4942f0a842b68a6f076a271636a8fc50cc609b412f809506d526c65dc8626817f1ca481989b104da15b405f8419205236447e240bf8e520f1c5369033136202fc1368a171e2e271453d890314de077c1da809f19313c5e2be85850db6188c7f0901e942f285c4ff8a731e2d26c65368729136240cc80a901fa03e106481489c0a03f40a44e250158e520f1c13881df1b1e405420c90291b21405680a902914dd40561da9014936315b48198a1714e63f1413889b1083226e2539c3b520a22872536c729206640a44b4841912c129ae294825e94d30f44535902914f2104c5344a6b8ada40ac81483c514da29ac47d83d514e6407a815c56d076a409686c8f2ca03715b481585af0afa27e423289fea02b40a453d4a179456106450b401f9cb241e425485771ffe007a809cfe917d9403e08a856aa0170f848754fff850a423a75fc4a920163afa3afcea72045007e29084a920f239647ff801f04561d7a801c33b2005402e26f8e2b17d9400e2978bec975f06a45d74fff845634321a6c22906993fee4d3883b0822265a66ec4dd19b93fd6257853b230d3fce37c83389fdf14ec6864fe9a3663f8a72bcef51cae096a702c8b30686227a61dce051a3610124a0cc3b080524ee49d903d12813f8e29e80d49fbf19c42324ed9809a3b627ecc5311fb12a5e2988a969fb30d0c67f4c81990240ca0bfc27f02fd320664090229f9712bc29d8845230d3f1e2988343076e33fa14fc29f1f163f0e10c833b1e8110ce292853b1b0e10cc727430d83c23c4a184c30906191ade1a086b72161322629082050c3a3222219c4330b413ef60b8907c886f14942579173086e361a67dc41b19f5315662f82c51e81147662a851c9cc70f84731401f803e007429e822b06ae1472616c53d0a2d226644c8c2c8c8700ec32145518aa23c4a640c57b0afa32025f5cbeb09753eee7e68f210a2d3ea6198849c9eeb2c547ba8abc9bff46b412b4c7988d231e26edcdff1bb53e96877912e9e2715bc7894fa38a7a43226abc1a91aad1fee338879a861b0c3425787fa9f3f0e9c2d0425584aa097c29291f894e30b0c53845058a0a086a769ced31cc136466c88a689f3b43bc82c4f99893a125c07f83a10795336e66d802f06b9303e04f82408f3b303c3ce4f899c961d521d1cebd074634ba7bec4af0eb920760fd881c8ebb32cc3ae80328f3f3f343cf8bec97ab2f541058bd69ef3437c4f3841510993b9e01782f69d6f0ee41da89869c6738cc41d8419106538ce20f841b134d376e56783b715d530b644483b7111d303e616820d181d22661dc83b5113118760fb861d1a1936461db8a6e86370c6c6104d819b6a055468745cd9c66173406c8cac8ebf1d7c7a0431b9b5e0c6c6d94d4b9b02352c60d820f1b2136066d58eb71b01371e02982f697cf371c1078be69b8f33940a68d1298f738a4773450598f6083c2824c7b9b8e31ec6ed4dbd9b7a309c18c8c229b7b0c7418f8dbc9eef30a46df831b1b8931066208df10636379a639c06d18e53dd611089e69ee7181c1df876f093931ce1da8c7299f70ee46bc47d599f642743ea47a38f4640f27b7c44f0b160f5c7d78f6b864e1d526d4c4a11b5131ce092832318e60fc2381c70322413d6e81483c49dbb40a42c090331dba3a1c6cb896e9eab29a420c8a7a94bf297c53190cf14c93b7676e8a829ea31a8433884bb0aae0fba7a7c5770a52439269bc091011a097265dc0431841310e2258cba987734dc2044c2fa24236643ef45059876310c2828c2e9e9b03940384f4980863da412f4e1583c638527a3c4a70e293cee279809c93bb0204021870d216523ae1dc89dc902b0cec61c46ab8d5620544754f33815a0352255c4a709552abe1518aae8ecf0a843b34e8181be3a02523c0d9148d39ce18b8e729e1f03a47874ae181d22b82360c0e10d813216279908697d300bc5f44087810e32121a6c34d0a313ca62b786d29d2701647494f19834e44a2007c1a3001d080610682008b5715cc2d54f0f87163d22570c1a322dd12ce29090f8828312cc1ac814115c13c3602982f89df30c3c1eb90dc9c3f15ac16483f522250c4601783111c3d3bde0dd84531b9a04348a94ed9849a3f62751c46f055e126a750c3430709284689e8a109ccb3994207841d10d53a1e4ff840f13f5122e0d6848a9cef0e841d185a09a5f150475e4c8d9dbe451a04eccbd0406027263ec57d0af62a6a607cc8d18fa303c6974e6b8afa3a8a732c86f082e2a023dcc3d50f71320654a840f15092bb66408aec9cb70c3c1eb87551f5d38fe0178e1f87be4372028c05100652bce57982569c2f04ac7554e0984f61ce2700c44f1c9d37ce077825a9bbf0d0c1b34d6b82c20a7a6b0c4b31f6934ce2958d4e9a2303cc6ee4ced8686088404f8ca28a4f15dc2938e0899bf114c39e4cd982be02548a94cb588de1db406a4ca58afa09ec093841720d5325e152872c98bf34347a08c558a7a0d5a61fc1db0fa130e623a8f6e97a3) (ReplayFast.packedGroup 6 0xfec373475f956e1d7c7074d578946381c341869d097534864268221110d333e858918120c532e64318a51082228fa5f9cbf3083a105c4c740999cf6026263ac2df00ad2fce417840f10652fbe7328874891b0fec7204253809a2fcc8b3825309192f867958fdc97b7037404443978bb6191c1cb91bd03f92f4e0ad8ccf02aa32e25e7cbef18ea2f3c5ed815917c12f3e63a8bcf17a51ff63fe8d4a903b207440845c98102172407a849c99fb006c77349c59dea271404048eb876a23aa671d191109933661d78eea99ab36bc1cb8db68a8315042d04cab85420ac4653cdf315e524ee720893a8d2f112c34b4c998a623cb25e8c57519152b5602a8032869712a41a54ab7a062425a557c57312ad2a7e22c8efc94f315c42b98a3894bf078c7db491b8aae246a4dbcad51efe07844db49019202208c0f1883c942f2394091884c935f189c31086150c6e090466c87a8933b0584524497782c21ea24b7cf3d05e924ee0ec8dfe9203079485d44eb89d64622048c091011a096a425c0b312010bde7db8654816b0bdc6e380b4878b188c31c884a86a3113487383c4815f148c2c380af036e148c70c835101a902be00a80ae869f11dc1a740af8a463864057492986f62f42487c163208523f622c82a3070606623dbc7b71aae33f23dbc1a5034e34822ffc4770bfd02be3db80af06a225fa3dbc45905461edc8a9810d21e522b60188caa837306ec7d089210a1206e2425ceb3133a1ea23f4cec51ee2065a2f7c5ef11fa05c23b0c1ef00ad0d462918fe306a11d7e29782191fcd1c7e8058eac87f30fe475a913b026d1aee7b88f9a870f083c1c34599895e1c7a29ec2a10d7513ae0f2876087cb0a9454f43c592520f921c3c38b0fd10a060b9890e80c71fc47864057878a13ac140875f04ea0ac402b853b0a7e166202bc01f078a0a8c275875f05621604140805712760ab42cf80d100c6320202bc2ad04ea167c0b984270a7a026c2cc805714ba0e1c27d8df51aee37c43b1c1a30902284c570475f850213ac1e282a3208a1d7c29d853f01aa30bc3b1475f803e160427d82070ebe160414c4281878a13ac8d2884b056222b43b185a1050243242ccc2a301aa023c0468599194d0a06292828122e21e12456c01f078a0a8c27591a510960ac449d82ad0b0213ec5d088ad190124ee22b8f5f049e1ae635c8198915b11c41278bd08ebf37643af484b878a13ac8d282a3208a1d8c3e9d0c901a91d8e15181b718d202b42cb85990d731d8c0ce453d889a1494634904d0fa513ae00f83c50b02212c275853d0a5a161c2cf86b914be408c819857d12dd1ae6238895b0de514f642585810a760a6450b44eb9096007c1e28581089a14f429689190ac2157c2cf843d1b320ea41ac85410062080c27586b90a0114f600f83c5089a212c29785810a7a14ec2cf897f19aa24ec14c88ac92773a9c6c88d610b0a409c36d86e1023e18e42d88aaf1276057c36f829d12ed212e00f83c5234a26bc29685871d7a212c6718a5f8a5a161c811857d14be326475c49afa34a007c2c085a1053226bc50bc01f0b0222b43af49af895e3f2c8c38deb226122b610384fb115a39e46ec495b81e63f042f7801b02e124966c387070b224532456c4fb142d212e42588ad1ac226bc85b8a78909719544258f4b12a6255484089508aa32b0c81e8ab6878b15b41e2895b003e338a1e2c3c51c0222b41e28e010aa23c7c32a45518aa2160400f89251cea080c8118ff51cd53ae680d8e87a04615f47434e01803e40a48198a93083a21c25dcc78504ad0f1600f8bb919c638042b690290da635741e24e01a04605147534bb9977222b45dc8e010caa1ca4811857d214e27ea700c5811d7a154400f89249773007c5dc8729120b3214814827d120a1ce454149258542149429d853d01a213ec10380d50f0a2494076825e9b23446c4ac484b9372433c4da4551909615446c89179135f40a449c45518aa240a44a44551909626bc0f085509b2322b442549af8ada3ae44d74d6184f609f44af484b803e15b4811857d14fa25ac48289c71b1a09c44254ce3a05225aa64cd0291b1a0482642d02914c931be63e90229773408c2be8a0094d315e45344a79934a433c4ca4a77a0f61952534c5251c0115462a89022942f081c8dd4a03a36e0b4a494c08f0126110248cc2a31001205e06f89288feb04a47fb852f0fe905ae0b5881688173eec20549098b3e0b4428b4907866a13320a0cd611f6a0b140a0490188ae006c09a891891fb2b9423845ef8376114c15185ee91f73c2c8cd48dd89fe45ea238c1bb08a63bdc238455584be296c15d401fa052007c46e84570aaa40cc47d8fb119ed23ee4ff82e318dd23762aa90291cca40ca3ddc44d0d9314a42bb8e4e8d730f7423a87952349155600f84f388a6438205fc45323661cf204ec2a51e9d007e00f80bf0ada40a453b86b913f6285c4b286d3204640cc72f855514d23fac279809d13851ae646e87bb129227e432a87bb0d7226bc13890d90d911ae62bb82a10a522ba44fe83d5068623ec35c8a0291f714a46718a7913ed23762b6890911ce23f446488fb11ba1b4c81181df1e0123ee2bb82a10a522ba448083d5068623ec35c890691f714a467188fb14f3104c8418ff694ef40a405f85810ada2ee45408a79076e3cb464090330a5e321453b4bb99772))))) (q (q (q (ReplayFast.packedGroup 6 0x3e46d9838d1652035c067836105a63694162826106b2140c0078e970c22172c3bc81a70735003e11b826100be08947ed81c1002635f43e3818b17b6069c0d48d430226343a006c05d010a017c07c8db3071a2ca406b80cf03460034007864b0b96199c0648e97077630841b0836301ee36c46d380491b720cd4246400d80ba03e46d9838d165207c461080f71b4e09846d282cb0cd619a474f85c3001a44746d8400d85a600fc6be81cb00190b4e1b082c50f890b2e59480f91b66035c5c083bb06c20d8c1698db083e3068c07c8db3071a2ca406b80cf019219ac34783bb06c20d8c6d892050ef9032601b8b290b762dfa02ec05f01f236cc1c68b2901ae36ec5118da701f635a40648db1057e0d8c1dd805d0cd619a40f886570a6d03266dd8a231b4e03dc07d805f0192288c6d380fb1ad2068c07c8db3071a2ca406b80cf0a6a07c4335868f0776118c1b0826f884e1df20f8cb291d3e4742064cc21006e35a404280f91b662ca400785b716fd02260288daf1b6e03246db8db1057e03bc6b481a301e2369c02f80f91b660e3459480d703e236940c5808883e3013c6d880f101da03e46d9826f057a091c7c981f1099612ca15ecc210f92190c6be426f857e03e46d9838d16521d5a064c0ef1ad2068c0788da700be03e46d9838d1652035c06485b70b8216ec323866f011209bc1dd85431b4a0af41b087c51b7503260778d69034603c46d3805f01f236cc1c68b2901ae2e0406483bb0a860d846dd82d31b4a02241658e9f04dd0b4e16987c4859703bc6b480ed18422ca40048b7e84df2ca407c8db3071a0bfa064c0ef1ad2017c07c8db3071a2ca433586671d3e03245b2800e819303c46d380cf170209941308dbb1b4a14541ba82d306b101466db864515aa36c41658051193a03c46d3826504c236ec6d283750f8901466db864515aa36c407c8db3071a01442e285c70b7619bc0648da701f603dc5af8c2080a336dc3228ad51b620b2c065826f184203dc07a8da71ad209941308dbb1b4a1f1428a83611caa00fc2ea844b1afa33848b181cb00a109be56a8db101f236cc1c6826f1b4e03ec65e426f85962ca41328261019236ec6d2866b0f8a16ec1b08c6304de1afa65ecad51b62031c07c8db3071a2ca406b8b5f0b6e1704345866f240d30ee0bb8d4296bf35a401b8b2916fd2b5607c8db3071a2ca45af866b0b762b546d380f101f603dc64e8d69184200dc5bfd1e11b692d7e59480f91b66035c1dd8363193a03c46d38ad584ca2b52322c0f91b66016c64e80f116bd032659480f91b66035c1dd83611c5603e46d98b810a8636ec3a7908e80b703e46d98db7071a2ca406b80850c8a343c02d81a90191191607c8db3019e032c3228d6923ce2d7e6d3854315ab36ec1358db8902f308401b8da701f236cc1c68b2906c6205c3ba8233046e1f243e1d0071b4919166db81a3010a03e46d9838d1652035c3e180c98c8a0324333842707760d841b18ad48f8706ac59480f900b23084194849b0f852ca607c8db31b6a0c7c18c8c211b5e36e407b826b1b4e2c962a18dba963f33841ccc3991b612b567158db0944703e42a18db2891b0b143e2835905ea369428184cb1fb635f223fc31d1b7209ac6d7439982e605dc6a1810d049503e607c8b7f209d06be81a803f046608dc6be80ff9446369207ec23b04e503e607f8da704ca03e4610805901e6327401b808501fa35a406b81af1b5e0e646da831d23c216dc322819f03420e6e6a18f711a1d06be19280ff1b4e099407c8c2101e6327401b808501fa35a45c08db502ba0e6c2008d0f035e0e546d8836d1c4211a41e341af83420b0c06b80cb1d2606bc3e48103091a2b521cdc0f9184203f46b48db502ba03fc6d3826500b203cc64e808501ae36dc23f839b03463a24064817302ee109c61d8d4282a335a4610815102ae2c4e7628ce0954315bc375459d96be1672448c27103c2224238dc27103c21c6a0cdc19b0432353250cc7a508e611d42a04915997a13dc83c40b38166097a19ecee31d1e0cf2355c6ab111624540918a1894b3233c4a88123105d27ce22c85770cb526ae88a86210d0218dc7c58fc31f2924ce2b88dc0918329642b98625135624cc52c8aa120ca23024d5ca5913e626ac294857705422a842c390e50f762c4c5928b1f214623024d5cb291e52397c52c8aa11c2a26aa4d8c2711fc2077c4d849f393e629642b98aa10da6397c7f089aa935f09f40ef8feb04e226ba284c1bb0a113ae62bb856a94372b4450d812b122d3ad621d91309d4f0e8406a4a798ade29e273dc57b1da238f273cc01d22b139ae6de8f768a6f14dc1a44e6588523c6265fc2a1197d39368ae89f122963e044df49f19352452c4f84e198ada3802703c2a3153f15dc54f4e018b1e3bec8114d279a4e3aca6f9c3d721860b6c6f5cf9d0ea9379613d81fb1c9a3f826eec123035a443a6ecc27103f6460c7f04d9f84e230da309c1e320d2184c72f869d1fd615645e44c3783be30dc66990fc99e7367c18f831918292d9e6f28cf2951f2a3c0b08b66978f2f045e3820b17852fbe0f581e900652a265f78e651512104454c45d1839a17421a8c055203a37740f483509b8f038403b4d9980be022c1c8864a833b25ac851899a808b06740cc810d00890f6e22b8fb521860f6c7de4d91963e2a440fd89a09aef) (q (ReplayFast.packedGroup 6 0x2247a68c2081131be401bc18d006e0cd46dc40118c8e176c17f80111d5100de6d98d69044a36dc0298db5031a0c5c61080370112075c64e408981d2016c006808d1f720d7c1b083751b620e241dd866b0cd216ec32b91e11a3200246be8349048e1c5c10d4037984236cc6b482251b6e36d40c6831700b605cc01b8c9d0312350c0cf8f370bea177c19b816c806f03a402d803718ca16e42de85c30bee028c7f881b106c2022219bc173184208946db8db51b66016c0c48d43033e3cdc2fb84010f9636ba112c0ff044a343c169c10b21e50af602d8bfb0bee1f2c16542259b6636d40c68225057a3082112c14308ba08940c642bd862e016c15e82cb9b5e0b261938db8857b03940d48001072e1f9a112c3290811075e07f805b18a630ec40c41a78a0236e20c6c0ff0b1a342c6da41518436225207fc05b02a236cc6da81a703ae223c0a88db3044a30846da81a701fe343c0eb805b001a120c6b48f651a8609642f085bd18ca32740c681be844b069c006911683af003418f9117184103fe6da81511b6600340eb831f01fe36e20ebcdb502a236cc0eb8daf034e016c20081f19b6e11f444741d79d8a0f5c31a41cd80b61f2c36085e11ad2096462e8d42834f36e418b8db502a236cc1f3805b001a0c9c6d781a7026638bc61087cb0bc219fc21084831ad2060c6a18259036b3ab468741a782a236e41938daf062e36d46d983e700b6003419a8c210f9619fc2108483037e35a20b6c2591a1d05460a8800d02da0e741e6416d82da0ccc610831702a200345298daf1b6a0f9c6d881a71b6e0e841e641a7857e016c2d180f91ad206861b78c9c82db0f1c0a8c00d02a236bc1cf906c82a30ba416e8db5001a05f46dc831d01ff38bc61040fb84b2350a07cc31d01ef0afc1c8875718c903d66d980ed801e032619b8db8818f1f6c32d85ac814b003471b408586c60dca03ec3631c590176194807c80b7003471b8c2101ee36d2009c38f071a36ec3b58db6801f0204006c013001e32740768151001e32740768c2101e2369c02e8db7002635a40d180f91b66120459480d700b6369400682470f923b546e3405b834612041c6914918d5003602d800c801f01746db80131ad203e46d98481071a2ca406b8085077619b42fb8ae1014a33840098d69001e05cc0bb80fe814b03e46d9805d1b6e004c6b48481071a2ca406b803d02f6021486880a2810b003c07c8db3019e0d841b1877d1b61004e00680cf0e9203ec64e8da70192004a02dc1d70455004e00985c5019e1d2464e80f5184200dc00780f91b66035c47680a51b620d843be4013802633840678749193a03d46108b290b7631940ad8db4802703d407d800f00ba36dc0068c5d1a86069c0298013039a016c30690f680b7003400981cd019e1d2464e808501ea308401b80fb1b4e03e46d9805d1b6e0e345948c630b9a16e413282610b8636ec6d28c710456145411988ed1b61004e0678749193a021407a8c21006e03ec6d380f91b6601746db838d1652035c3e48d7d18c6173411d85b904ca09842e18dbb1b4a23b405282d31b61003e213800f0026350c02d8c9d02f23384029800d084e003c0098d4300b632740bc8ce1021e01743ec8e9480b70174006842700261f646a1800f02e603bc6b4817519c2043c8df4013801e05cc781800c801f03e46d9805d1b6e004c0d08d6901f603d40b68c9d00ba36dc0da80c700b6205c6d7800f1b6106d606b80f91b662ca402e8db7071a05b464e81a11ad203d461080fb1b4e118401b868f0d1a16ec2e18c6304e202820d0c05d1b6e03e46d98ae100ba36dc0d180f91b6612041c68a1282db03e46d9805d1b6e0e3407787631ad103262b48b81046608dc8a68da480bb36d402e8c21019203de6c0815b1625017607c8db301ee01746d340c9801a308406480511a1d032607c8db3019235a424180d703423a740b641b38bea06d20b6c16d001903260068b29019e1d2464e8c650b6e176c0648d0f02db09647f28d4281930034028c1151d5900360288c9d01f236cc0788da7001a01762a1859f1b7501460b680cb019e01746b4874d1b4e01446108b29019240d4119823b046e1f0c6be418b871236c2064c16d0196033c006805d1ad21d340288c211b6a03e46d98b811b02056c670810b08020ff41648803019236ba0b6c0cb019e01746b4874d1b4e03e46d98b2506c2003407c8db306c636c41688b810ee101760288c21006e36d40068b2901f236cc24191e102ba16e42de85c10b8617dc33781b11a8605b41b0836300b905b659480f91b66035c2ea80a3077633841c4839880a301446d7800d019e2e0416183291aee36e2028c0ed193a03d46b48db5001a03e46d980d701962e04024805106c20d8c6d882c505a242348a78eb5084e350c0bb819f02da059c081860082db120c2f285f10365014607c8db3071603d46b48db5001a2ca4787866b0cd23a7c32b85c31e4e03b464e80f51ad2175467080d7014601440b98177084e03fe0b68d428193369c6be82bd1d7600fa044cd4300bb45446d8405181ae17540518347163d003607c8db31b6e0034009c47d1b6900366db80511b5e022464e800d1ad203d407d800f102e36c2007c0f5184200dc07d8da700ba03e46d9838d1652035c00783bb0eea19a43e485c30d7e08cc11b80fe801f03ec6d3808500be) (ReplayFast.packedGroup 6 0x10c1d087591b4a36d40058db101160024670805b01c201dc18e847f1b5e36ec20082691862343a03bc0e10012338401c8db7001a010c1d087591b4a36d48f085b90b8601dc64e817b0142291c1198f631b4d01de006808d1d4d010e6da8db7001636c40048ce1001a36cc02e80e90906327404687171b76010c6108039063e47842db85c10a86013c305866f1b4e05b405e900d1db208cc6d28d7d038a415a021cdb9066a01740218c9c80bb0024670817b0055002e02e800b193901760048ce100ee35a40bd807b005636dc02e8d430876388202ec0771ad20024670817b0056041c0cf805d0be638842f38ee880ef0cec03b80891b6e00340b1407780ee00348e54077801e03246d78db50012338402d8db3005605cc0bc8d430146343c5a68db708fa0e2c0d4807681473bcc71c811322d6125203dc33b01120024670817b00f600aa044cc2101b236d46d8800919c2308401c805900b602246d9831f00e216dc2de867f01461a2c323838d08fa36c402d83a5075236bc6dd91d109a23bfc21285350b0a117c1608e3b1add028e6da80891b6611f4610831f071a016c0048ce1007201c42e0866f07760d843be8427184236d46d9831f0012338402d803900e216dc345847d071a117a044c00d056636e2040c00919c200e402d839d073e36c47fe8dae809346c4038402b80b636cc6da80810092029461086d1046600ac02a80891b4e08dc7608da48113003413b402b8466003413b802a80930c640248dae810336d46d9800919c200f402d800d1b620d8c0448c2101460c5c04040a380b60024670803d1b6636d46d88363011230840068753239636ba044c31f011100ae6108d7d00b6369c3e487aa80170dd40068f8500123c445c0800d001203ec6d980a31b6a0dd47c28173058a407402782f90a52002c0c8844d1c3635a40158e0d1b6e0af42548d0d18423b0c483400b801a00240278375058a0be45c080fb1b6636d47c2901d01fe36dc23e838d021200ac7158e0d095239d4805800a821336dc0048ce100b6109c8738baf036903fe1ba82c51d6a1f748a740fb81460dd402782c5073a38848a183311f6a0be447183cd04a60d42051c3751f0a3c447df4093863236d2024c317001a0124040809280930c5c162800d014638ac21a8049147a36ca024c3b1062e002407f8faf00920bca051c317001a0db404080fe802f003400b40939842024c18b80a306da03fa051cfcd058a00347158c050fb23e6c52982f305e2165c6d980552272007c6ed4093862e00346da831f1b6638841b6843b180a0f2203ec7451a1d01760048ce102ea36d402e8c2100f70b1402483330e4d01760048ce1033e1a4c6d9805d17f636dc2008e211b5e109c18e869080bb067c0048ce1020e343c62c85e900ba059a03bc1051c3901762138e20806f0d841b182f3009e3272004c0a3006e016c0068053001239fc1fb8451088e327403b8daf00f601746d88e211c3638346d98db7093633546dd80df18ba38d46a187b71a1e1ba40848535060501ee03b8daf1b6a0c6418e81891b6501de00483f7014601ec8cd405d801a01f4051800d001239fc64e80139b6a016c07c4009802636cc0048daf1b6a388c610831d002636cc7118c210146316c64e805300b631942db85bd0bb619fc02e83e7027e042c08680fb1a1d01766da803708f6016c2104013801236bc6da80a300b6003418c80130cd616ec02e8db100ee3274632807d8dee308203bc37506bd004e0048daf002601dc6da831907160ec4029803708f6016c03e8c2101ca062c1dd8c9d06c2319488982f90b7a0ce433f84cb00ae109203ec00d0ded01de0518d5e80bb36d418c8c10802736bc6da83190716028c01b847b001a004c16282d91b623e1464e80df00f9004e1fa83e71b5e36d418c838b006e11ec02d84210cf619f4323866b223a36c42018469074e44c43bf8361193a037c1dd400980120174610400980f6028c0048db3064a16348cd801305d2069a009c325073e00341e540098012327403d80a3006e004c1b083631b6231e4715401380b636d418f8c650b8219bc2de85f70b72170c06c80a3006e11ec1dd838d071e0e246db8dbb1b62092c04981af1a86369c0d880131ad100266da80a300b600347dc835f18b60dd41b08db31b620e2402e8c2101ca0c7c0c5866b0cd216ec32b8d1900e201dc6be80091152091c1a490f704d6141202ec053001a017203dc05b001a040c085810d1a1e350c0d2807b193a0b2475485e30cde062c0408c208317028c62d8db3001a0d7c6da803708f6039418f816c80f7042c687810d1a860b0c02d807b062e0ca476d8c2080f7042c687810d1a860694088810f020636d401b847b00b62e0475485df0bc217d42de81b11ad201ec6108c65063e36cc6dc839f0dcd06267118c2083070c746da416d86c20dd40c583ba81ff36cc610831f1b69028e3f080368113319406c8f52806f063401b83311b7100de07f80530112343c6d98db5006e120c6b482251b6e063418b805b014636bc0b68335184207343e584270bc209646a1843b1b62391407b8361034105b66da80a3031a36cc01b84831fe635a201bcdb3031a03fc1698d0f006e0e2c1654089821604f201bc03700a603fc0518daf011206946a1818318a5028e164818c811336d46d9818d062e016c00080110b6e))) (q (q (ReplayFast.packedGroup 6 0x398a03ec8570e2225c403e873d196a05142c5844710aa195427888590e26217203ec85310b601ec5e5885c80f71f5442b40798a423fbc18082ce80ef10442f5407183b601be22c82a5016e066c2a3406781c63f6c01d860e80b31144649404d931e2a0451b827b00ce2c240268d85160d013651b804d13c214a4540898f00ce341c02c82a111463f44569806d00de2454102807100eb0cb44e2406f931e2a04451804d13c201bc5858067161227cc4918123199d01be02c8fd1131e2a040338d071912228c569806d00de4424038caf515a60f1c1da8c2680df01644c78a8100ce341c64488a315a601b411e82ed124604ec03f812317ad019e02c806717962c1a033c98f1b2e28da02ec5251859016602c8b0c80b7059400f4059a0522a02026ca81131e28dc024c57300cd010e2b981df156e01bc70740379ce23002015c31f1c4a363a00bc84910ba077c41a401388a2015a008c6fd05ed003e5fa8d39041e34ea006ce8f04b5002e2948aaa80130a84535400180120b2400040098022003c6d980a51842016c6da831f03e2003c6d980a5184236d418f80130022000416180431ad2002c6d8800900b600341fd8889037e430c01b4013814a30840078db301ca002c6d880011b7209ac6dd839505860024670803900b600341b08db5063e01c42e0866f077611f46db83ab21de1d640028150802300046dc826b1d79003e000800d073e0f2c5c0800d0002003c64e839f001636c46dc826b1b760e540218d69001233841b0837906f60044687840107fe36dc21e83cf08f638a40098d43030e346a009c10702f23992008c00d0002003c64e839f0022004c6db4011814a308406c800919c200e402d81a9002e1cfc6a185dd02f2465a007c37d2011000600080ed1b5e30840c1800919c200e4000801102e6002c6d88daf057e017c0218d690116016c5c080f7223a031464e86510bae06142e08d4300ea440408380e30b4a04bc6d381dd056e35f40268bf08003000418b800f0635000600880431ad205cc0158c9d1b66000402c80e5009101660058db11b5e447432885c10022010c6b4817300563274000800919c2016c880804980f23082008cdaf008635a40058db10012338402d80591b66004471c8c21063600e40728048802301646d98daf001636c45c0847b0022017464e80df06c601ec8ce405d8fb60e04063401180b236cc0058db11b5e0e44610831b0021016600080431ad2016424884931b6e002c6d8800919c2016c7b88faf1ece350c214816a80b3010c6b4800b1b6236bc02d8e39184236d407c807c8023010c6b4800b1b620024670805b0072039403885c10cde0eec1b0836314b63272000c001001233846878105001636c46d782bf0722017c0218d69011601642ee86570b860d1c1a484270a0600446db84291a8605bc0b98185193a00f405385a50466070410f822f1b4900462cf8daf001636c415f83911a1e000402e80590bba195c1a4911d062e0044006821b1dda35f402f800b1b62022c0048ce1020a0afc02085a503820e4432b85d9069101660058db11b5e343c000805d223a0c5c15f839100220024670810500be010c6b4808b00b600345c081fd04b236dc6a18eed1afa010402c83490cb2169c0e081c51b4a10e43ac822b05620aac23b816f04aa09240c74059801a023c38b800b1702140c02c405d80123384082800b1b620afc1c8805b001a2e04324864d0cae17841a481fd04b2140c6db8d43011e1c5c02cc21b087247e2008cd0f1b5e002c6d8800919c2016c610803900b2004488e40599842060c6d74013808638c46b440118c9a19442f085c101861cfa000cd0f000236cc1b08daf008635a40068011193a004c6108333081212441e440138016004c6d840119a1e00046d9800b1b6236bc1c880431ad20024670805b1702316c0c28d43034a01646d38e23184200e40718db5063a01c400885b680b3316c0278bf1056d00061b0800919c204140058db11b5e0afc02f80431ad2022c02d800d06c632740278a5b203a1ccc0b98d43034a01640758da7048a09346da8da51afa00040e28f3480b306940048ce1020a36bc0218d69001636c402c85dd0bbe179c6cc8167085236dc3a483af1b7609941348da7048a369202cc1a50012338402d873e8087020402e8c9d00ee010c02c8cba8087010c0408db3090203a40058db10726068c045800919c2016c0498e8902e605d46a180811b6603a40058db100860e4c0d1808b0012338402d8f6d100a343a049c08100ba3274046800d017a024c0648dbb04ca028c6d34093810236cc6d78093001636c415f8e9f01023bfc6d940c9875a035205ec081008636cc24080e90346016c0d940a38102017464e804f170209a46d2900d07060e04518407785960c5c040805d193a010c6d9848101d2068c0058db100b6003415f8db51dfe193474f85f70cd601dc79b408986fe04647e040819c4630840448d43011e36d4070800d01020352044cc2101c200246708089001636c402181a300b610a463085e51e7102260048ce102e605ec03ecc5b1939010e0058db1001233846db8db500860e441ca8daf1b7602240518c21007247842db85db080201f2051c00b1b62010c1c480f4811336d4006831708fe30846dc91ff0f8101ee18b800e80ef05cc0b68f848087010c0c48db7001a) (ReplayFast.packedGroup 6 0x255450e806d14560f1c5398dc5184e37ec177807e822f024c3708e3c8127024c08b416d81063a6410e409381ee19540b582a102da4614026823d11e21a5c52084ed13fe05ec5258bcb05be25545268c89010605bc50e81fb02c23a646a480930ce6132c25485251f760de47a48dbd0ddd05ee0b580f70caa05b427686a502d61494150878d097e33440ed8a4d0a76361c3e98377193d05b6515816d14963f4450e80f70caa05ac25485b10cc614943fa416d945605ac07b86550d4a14940b38a1d0976128486241678b62198c35284bb093e1fd207bc0f7022f2cbc52840f78b1603dc525811702d6059c48a8a2b0aee27fc27884f7149a255435b8343148239642618ffe82cf045c026857101ee292c4ff816b0d2e29044aa83d50b1613c452684a50a6215fc0bf8082822f05ac07b8a4b0a520a8408b8d4f1455045e0b580f7149614a4150916d14823f4450e83b520fe1984351858b01ee292c4ff84f102ce255207bc9bd14a2128c07b8117145629cc25d86a70cca28ac2c587ef20fe290208bc57502d61a5c5208117009a37ec3a340f7937a29444ff85b312aa293429880f682d727fc0bd8a4d02da05ac2548565165e29442ba89550e4a1cd40f781fb1b06060427e416b92aa05ac50e818182f629345978a51137227fc4488fd1149505ae4dc827102f629340b6831702d6060439a852111c63eec4ff861d00d644240fd806d183e30a47698dbc82d705ec80c817b03de29344ff806b03f6132c0b54181862e05ec4dc827102da060c6c981810c3a13f20c1c31702f629344ff820700d63a2c0fd806d181906064dc827102f629346bd81fb13fd05ee5978a51030213d450e8bcb12aa26e4138817a83032cbc2c58a5082f701ac4aa806d12aa26e45258735042e1814350818082db05ec5978a51137225540b6865482f72554526817b0caa26e44ff90b10d461b1c84b417b92aa19545978a51137214c4526816d9796292c38d808282d70c5c03691091855059e8588a4c82c705847d64151a1c6165c3b3411da36e04720a0cfa3095e45cc383859922fe11d460e83570b22249a09ac27103be384c7f541199fa22b9a089c1e31ba212fa041c113141e15cc041811905ba015c0ed8e00825f3c048114119809a283c37f887e8107042456381190b1204240418ac682330464089cac70213044c507887f021225d208ccaa9083e21fa08bc4550cb5044e5618a0f1b2e25d2084d0ed1fa22aa40368109009a049c20a8eaa82133f441eb91090211043e7dd8e6a821b188c70a410985d22ad453189751fa22aa42bc8bcb158a0f1c0fd83b50e4a309a083c3b509f104166cb89a081ff0a8406640eb917e078c41d40c18ae601aa03ec2e9003d01ee075807b00fa0a8c1ed81350182161c29683c7113205f438681ef002e33cc6d18e2b09fa0fd449240eb85460f6c075858b01f70f5c7b540eb80f60a8c1ed811f00d60f5c0758849137a2132075cdd3213221c203ec5870a1e23da03dc2e900f603ac171847900fa06dc07d407d8af21d2c2c3807d026604d469687b10e2a0f5c762859f1bae0a1426481d281f715e43a5897e81d70ba42bc874b00fa03a676283f508090386157858c818327544cf8fc108e101f615183da80f715e43a582e91f5e0b8c1778579026e043c03d858b0986387a03dc2ef026e043c01683f50af203046b382db0af205041ae822f00f6131c00f407b918603140648d21194501ae035807b10ba0ba4035836101d201f403587110ea237ea03ec06b01c20b7c03e8d310dda218a070c85f10ae34c407580e1104a01ac07d8ab70d2e20f207dc06b1c0e203c428885902c205bc412885f109e081c0fd8d4681d701ac703880f0a5e14c42d0865508ba213c1a58851141a2162070c85f01c2218a035c06b00f62172035c0f910c6162c42a80f910c613dc42984f10e2203ac4078cdf097a37cc42d885910ae37ec035846481f3408c2be884e81eb113c3b4407b937a218c03d885f0ade21444278825207e1e2a03dc07b0b66214a03dc4b90aea1c4418b807b10be01f441280f510aa115432d883d04e203e442d83b91a0503e622a80a70786127203dc4b901f212e42ba80ff107a0a8407d8d3300f6216a07fc4cf01fe216c3ea885708aa041411e8c82820b35fc32a40ff8e221d4207dc2a101ea382c42a40f990aa03d642e80f901f6215c42781050b6603d442f40fb81f603fa082c85306c22234075880e81ff0f9c757807d10bd03ee75785b310bd03e642e89bd10c503de26a8fd319a103d642887b30c5e1e2c41240eb81ee20941da831706c203ac42e856f01ea345c42f40f59e3e19540b981450a7616841e391a510a211740b7885912362a3a075c361109e03d407540f7909e40a443140f59f4612a42908577109e2f2c42f80ed0a5e168468685171212076489991b50fed03b62a28f2d0d8e15343c940eb8caa3f4442983b50b1613c442f882501ce1b0c85840e985be2152070c57b1f1d037e2ba846f01be3ab408b802f0f82100a06fc409225e137c16640d9926a24b41a1891e8193381446140c7889e125a062c89f227e2082061c161135502f66c68949127207944b540179202005a053c1bd0c0e0352052c30f0db23be2051c125024627ea044c0f30111024e341863b053d01e62bb853b00f245ca045c5811c06007a040cead022a)) (q (ReplayFast.packedGroup 6 0xab429c8d4a80ef162c26782a3040e095427e8a7900ee1e0c4fc8a27145a28a40fd83d5094222444d983311b8a05fc29785430fa609d46d5417f8afe05fc5054077a1ae024c15184cf040e095403b8a430bd628d203bd0d70126119433886a1076e0a8c267820704aa01dc4fd8a390f0e12844488fd51fb21e8c4da81db0caa09662978525029731a43e94077812601ac03b879b1402047c0fd814b01c235b212ad0d70126133c7e88a9f1be61c0c1e38dfb20a237140fd89f913fa27ec0ee89f684a70c9c86e415383f615fc1db87a3207a156436386cd0c621a8c34d829509b2050c0a982fd210a1222126c3d701f6430a125cbbb1fd9091e1bd83c6848b09c460742378a9e0fba112ceaf1181087e2b78aae843b3acc041421b812a0f020abc21717a6055c0a78be2842f2f645ea8211041e335a105c00f17f2082c5fb415797a61f8a01bc03718023b140ad8cca829706ac672814b02ae344c6148f711eb907f61eb8754806f00dc68041f19aca2ffc0ad8cc883a7323c5f041b183a62a4c0d88e4683a7162c7e88a6f14f621bc27883c712d22a541da806d1be60f5c48181230a722f740ea87550f821e7c54b8c50839b31343868cf483670a2c2ad8bea8363078c4b44129938e26f44e440c188de348c2048e8d0e3d01ee13d8e5120c500f6060807b009e00f404186d50b6206c443c90d9025106c601e81cd010501ee09785b311063f447578880807b04bc01e88850362013c7e8888100f6069a0d8c03d110a030436a85b10da61a7409783b901ce220c5e58701110100f6097858b025e00f444084f7009e06c443c82e910f6103478487a510f906268058189006506c6097803d110213dc884847b025e00f444084f706c20f1c02781a709e2220c432861d03f6059e18a8e6a820f157425d403d825e00f40d384f5110615bc0e98d50807b15bc097804f007a21e4242840d0b1a21ec1538a74807b013c2b7803d1026041c420852502ce1b5203dca5f00d500f6060812f007a06cc02781b110f212f443e81dd090a21ec22b807a836306c4442823d025d06ce01e88410366220c0d88885025e3f4444081a7177a09c435086c51b5a08f443c403d8366220c0d8888502e604bc2ba82330542149464588011ebe21e443e887b076e0f540ee804f1fa2220425084bb02022fac34f86a70a5e1a04332869b0b420dac22e803d200a12240cf80d283bb0f54737840d08ba0fac43085a083af0a9406641b380d604bc5e588811b2e069a0d8c0c1036206cc44141b1825e16cc02781dd110207c45e8884103621a8436281d683e30774440812f0b66013c43c888d10f610342f541dd979604ba0ebc3b90a9609c40d341b3825e075c43e81b31fa2013c1dc8c98836722040d9887906861c3a0ebc4cf0a06113461c8475209615020d9c12f17a22104766806a836345f40d3412f910e01ac097888103661e82097c88700d606c40eb801f03b604ba0ebc6dd0b120ba416f887b0826013a0e6c7190ea106c65028886809f01ac0be804f112e06c40ed8e188363013c44b807d111606c4869888e8363013c44b80130e3a1cf2027c86700d621dc0b2806b036222540be81a71796224c6ec884309da0a8410381fb000214842b9857521ea013c156825e809f0254027838111120bcc1e0844f113106c643381b1034e075c42190970d8a188c7f0806a836305f40d885310399075e433887702fa14a403581a703623c8c09086ad03b642c489c889283a7078c03541cd9796224a0d8c1b100d506ce0f181a6836306c444b817d1c32076c703801e8363225c035817d1c3233dc0ed807d0d5506be20d84150099049652c8125024e231a0a6cc4d1a52053467a41a9933e06ec7839152834f069c0d8883a834f069c41a81a9105a01ac75788370b6605ac78f8e471072005c292816705f506a60d7880b0366208c1508d33104e06a441741b3836620a20e2c62b036b15bc2c741b380d6069c73488348363069c4de8834835f06bc0d38835047a26f441d41af834e20d478f8838834f069c39481a70e1220bc0d7883b0362007c0ed806b19be37dc40541b1834e1144384873c835f20bc2b881a71fa205ac38481af076a1d4441641afa04a069a0d4ce0900d5069e0d381a9105e20cc7e8816b081a15c424241a9834e3f440b5858b09e220dc174882d113201ac2b986f10daa3cb433285b10a6220e425485210fe9069e0d381a91c660b8c0b541a99076069c0358c3f00f9069e41d8bf3034e007c0ed883b0fa201aa0d3c83b105e20cc0358de11c0e202a0d2cee521e5068633c906281bf037c2c640678422019a0cdc2a51095063e225834e831b1e542d0418b8aca24220c4c5250699061e20a8c72830b3afc6334183862e3de20c0c12b02c505ee22981bb054615e48a087e11d8a24a414c858b1ede324c3f284c914e101c613e8d090f7a1bac090811f14b218dc038416b82d625820b6c3d50e4236220b5c82b129a09ec0b587bd2156047c788897a82d7232c4a689610f4e20aa06fc58b1d7a037c7514117a1d22a6207bc2af040e3004614815902a62f5c7628be4812705ac07b86550a4a024c31e8117149a12bc0b641178126045c7c88a4a822f045c5288fd1022e294407b865502d6133c644895513fe07ec03580930cea0a840bd8697047a461452088f1009a37ec1f6417b80d6) (ReplayFast.packedGroup 6 0x14a425590b118b6043c40f400f80123bd4103811f006e352c07b85a9101a003c059806b1bb23cba007c069001e0cba07bcc8f0505003e2d4800f101901a607b8ec8801f3dc40a1815900d6077c0078175102215fc6f2403781e21c2a004c58d055a0022015c0f7182500262c5802b001213f2015c207023e00ac10c8037031601a4059807f003a08aa034c80d00d6077c39186271fc23cba028c159103900de015857500a23ab401683e1045e15ac2548b9e8057081c2c5806900a20654756811f003601fc6a5802f101a1aac5e2802b02b601aa017c3e1005e006c01b41959ee200f4756801b00fe352c0ad820b178a237c5e340698316203464d82390d56053c035803d0057077c64d827d04e204d464a8069005634120c5c3d71bad059e1038166817302e40ca80ba82cf004418a858d055a059a0b4c4cb09f9059e0449109042e162c265870482af16342ba8a8702330ad471341138ad20f5c2658f4281d3075409d90ef01d103de00d8eac816b1144364408983fa04ea01bcaad098625ba008c0370112004403b8bd10aea1634151858b09e216cc22c82af0fd203dc188811321ba0f5c05a41138b1a0a8c157858b09e216cc22c89dd055a1fa40f78c9311fa057c27187fd002e3a9401e40f788b20f843da8e4b0db103867568115196502ce0ab8d4a80eb12bc26f8e2b0a2d004601b80b30b1613f46f98011011203dc07080b30b1613f46f980f700220f1c04482a304d2044c08c8ad715ee2a141db806d083609ec626813500ea279208cc411024e0464566806d0772073208cc411076e11940e6867100da1e6c56f41139126229c44e81dd116103de05980de81c313f457e8119078e22dc02683b500da049c0d781cc816702247e88d970166435c59140b39fa2162c12680890022365c5878b0111761044134828d163502a611b855b0225004604480110b16381c27e4011847a162c7e8824d00222a6c45d90ab161d00460f18010811302242c582a30152093451d806b01661044049845303763ea2059c58b049a3f44044820700d614e40bf40a980d6162c51084fd00da37cc51d8415153e28bc1da83230ca6197c3388ff70dde0fac1f8833b148a0f4c08f844d08863d9c0b48ead13ba0f1c0a640898b1613c42d9806b054602240be806d00ee11644ee80b30152267c62683b9012502ce0358415083628e4049817b191d02a62c682a308b22774035817d00da15d464589bb04e2099c61a40778b1613c42d980768113162c27885b300d60a8c86b817d012601b420d83b90faa0224054845913ba324c1238c4c8153223451340898b1613c42d9836100ef2234178407593ba165c03a4037806e01dc267858b09fa37cc05980f703be02a470380890fe237aa044c4cf0b1613f415185750112200426085211d722fa486e8ead236e3e92044c0890aea133c392858b09fa37cc0708dd71ee2064c77a816703163ab47c3821703e205646a5418b81e2062a054c0370b1a0abc267858b09fa0a8c54f85690aca15d470f84cf040e21cc2c584fd05462a7c1ee83e11be602a4044c92108da0222054ce851dea2f3c0b340898546114c4cf8c931b9a0f2c05480888167163415684cf0b1613f44f98df3122a0a8c2ba9045016606cc254856b236e0a143cf81150db102ce29483df07c22fbc05980328367133c2c584fd0f76325c6f989f3122a0814151852900ea3b840b38575036610142948ec51d5a04542b584c504be352c10b819102b20cba0d9c2a3208a133c2c584fd13e637cc48a84790a5208c487180d482cf013c1e3816703f621ac434886d03ba21ba0b3c04f099e059a07bc4cf0b1613f46f982a3036603dc41f81fb01be211c1dc873b153e0f1c6e29079040903de0d984cf0b1613f46f9806d04aa270c0fd80f701be392207bc58b09fa37cc1518a9f13b60ed407b83c7040e371207bc58b0b1a114c2e480f684ab01b42c584fd1be60a8c20a8127153e095422981bb1242267c23685c91f321fa41e580f31952081c3fe4255878e23ac0e641b3899e162c27e8df3009e273c4e081fb0366189c31086290d620a2c33b90b10aae275c05f89d308223c6a0d9c04f024e3acc4e5403780ee162c27b8037049a095413b81b313c6271c0fd82950c4218a433b829f0aae0a2a14fcf1b0822435c4f6429589ee093412a89c71a8a278a146cfdf21110a2e13d857f0c5a1a542d5829509ae0f4c0a18634836712840f18bc91b161aa44e1862b024e06ca13bc83f1b16212212ac1df1bb209547f590fd051a156401e81271e262a0a12acdd9099e189c31486a50cee2ef4438825504d3286425e42559bb22a0c546908921ae2a4a01bc037015b14e42c540378b16093427b807704aa362c0fd827b0afe133c2c682af055a0a4431986b1216200dc276852505463d647d180d5015a31a45a58bbb1fda0f9201bc58d040e0abc45e80f702fe057401b42559b2e2a0c438812721ae2f445498a7d097a104454687fb08c9062e7b88ec51d5a2b940c9417f8b1a0abc1568d4b17763fb40a9cead179d01de26782070b1601ac151857521ae024c12a84fd049a01dc20889fb14721e1c25088911c92322c25e8a27146a0edc0a98fd90a5e19542d087d30a4a39d40db818b18d207cc7c183e480ef162c26782a3040e095427e824d02fe12f403b417f8b1616342ba8c8b03de)))) (q (q (q (ReplayFast.packedGroup 6 0x494038ce4312c901a60d38127126501461df8ea2806f0034004803700d2069c028807121ae0132038c58b049a22342788df280d300dc0068009047a381c0348071191e047c0bd89a3134a1b5c0844071847a15d44b28991132a09ec85b8c8b127901a60d38051a1ae42ac4b44037801a162c00481a7006e13dc1268051047a35848488991132a25cc7668071127901462c5824d09ee16cc0d38051082225944c8898504f60edc4c984a10eb615cc6a088ef03b624f4134898d1fb23cb412c899480a3162c27b824d0b66069c02883b7130a2624134806880a3162c27b85b3034e0144093807512da09ec7554075834e1bd422e8069089a1aec7334069824e36a40ce40518b1609342b989850b5e119201bc00d0ae600240d3816b08361212006c009006e162c006894f00a2024c034807704d2254c232807502d613f40ee8df312a101d627b824d12ae3ecc4a84069834e106c208816b049a2542028d0d7001900de004800d1c0e435c2ba800d1296024c11e865508b20a8c0d38957006e25642d9816b0772106c6458c93126e0884853895107ae091c4c18dd4806f255c32a85751afe322c49b400d801a162c27b89570b663abc4ac4011864e0222006c8c70b16069c2ba816b001a022407484f1043e01d467d8092801b05ac056858b034e00340088951024a10545ef8cf516ce09ac67c80370b1a0ee42a1809319ce0ae4504403782d60ed44a7401182d6323c82f894f01260ecc20d80f7029900360d3800d00220492006cc5b02d6231c2c581a7001a00dc0178951082a33047188a86805f0f5c86e80b9080d00361d8816b05fa38942788957001a2544008cc8f20be0f1a006c4151ea2194c1904009802200242c584f500a244242c584f501be021c035858b09e213d42ba8093001a2eec01784e302fa162c20d81d302fd00be08990dc801b021c2c584f109ea00342b2856709ba43740178cfc801b024c043806900d6162c27884f50aea00340be806d08362f7c60d81e1201643741eb880d07720a8462683c70a563ab463d8bce801b1634043806b0b1615d427180e10019021e2c584f109ea15d409d81fd0d960c4c271807502fa024c035806d0836352c73083b9189901d626e8087027501a6035858b09e213d42ba817d11e601b48848069027607f436584e309ba01d420d8093010f45948aa40758b1a04ec03585751a963c2c15c8137181645940d6809280d3162c27a84f1221201ac0be806d00ea2f7c5a1806880eb106c20a809320be28e2028c0090b1613d40088d97221215cc2c58575010e337405980511e164582028c58b07ae101c27184f109ea16346478faf1f6a417c0e98597001a01d402840b38ae601a42c584f109ea05f409d80b300da2f7c20a8e43150502ce2c5808709e22294438881b086e0f5423588ae810f162c04384f109ea33f475640a389ba0382043c58b09e213d4729845522763ab2034c58b09e213d42c68311023e1d046478faf1f6a417c1eb853905ea44ec2cb90dd00aa01d427180511d5a0032028c89b116a22bc75088bc801f13748aa400d979e0ae405940098012162c007800d01f60f5c7e8858b0b1a0c9c19a90dd055a0142006c58b0a721634006800f002204ec0048fd1055a0144756400d801a004409d800f015a2f3c01e813b179e017e035827d0f7a01aa006c0110b1a00247e8800f02760ae40068ead02920142006c58d057204ec7e8805f150e00340f7846f1c72021a006c05f080e0f742c580690a72163415c813b001a021e1038216801b38fc7e891c10a5600340778156801b163415a82b90a560032034c58d150e0ad415c8fd10aea03fc292848f02ae116c07782e11696097a02fc3270b1501460168bbb040a085a01bcf71169a1022007c0091fa2004401b85a9001e1d046c584a109761a7c316878b050223a201bc58d0012162c1938331066a00447e88037023e0c5c2ba83e71ede0f5c16e8faf05ca384486e84070b2e166c70d81031ee21c9403480a300a2056c108806b0ae6078c45a8fd71135014602882b914b6082c12f8bc702f21dda028c051234e0cbc105815902ea01ac0f1881a80a3010408f879d010e035c028805f223a0afc086864901ca309a028cc0700a2308a086c05f223a0afc3a98649178603960e185a481af30940288c08814701046a582b9234e1a64051820d179a312462587531899028e6e28dbf1b861d4c6504069802216340348d4b183634fc15c864f1ac901a608f858d0aea16040348c151832305c5fa911d0c9219342e1867f1d02108c5e0815914b607c2034c15b0072108c33f85bd2202478406b80e50232358a01bc1db20322eec01b83d704a500de08f85a9001e1d040fd8d8b1faa01ac35486091d5a084c10a826d02b62f9a004c0110b16059c0b48008801f3e9c05188ff024e239a004c009001e0a8401b80f1049e39fc6494037823e162c01b806901ef3ab405cc115005d01a601b820700123bd46a5800f0b521aac0348fa7082a028c47f40698286162c77a8d4b0aea07ec034832f02b23ab4035828f07c20454317856b021a130c3a04069854203bc75681bf003602e405d824900b100de0048ef5040e047c0c580b30b5201ac79781fb04f615fc01b86b30b6a0a4201bc11f031616a40048ef5040e02cc0358f2f0afe09ec0fd86ab001e0a44317810d0e82) (ReplayFast.packedGroup 6 0x22fc056882100d600f413e857308f602ac44f82df05d2342c70b88aa815b001445f80ad1c0e227a056c005117e02fc45c806b0ae602ae1db838520063cb2002c12f10ea02ac41080ad22e60014057889e800b02b429d917308ba02ac410806b0b320d4c002821911660cec79f81610c7d02be22e806b015e11bc45c40af8ae60edc7368d25036a05d4320913c815b01ac43a827b118236140d340ab80d621d4055884d015a23046ec883a815b02ac426803d0e6212bc8b980ad0b2e02bc06a8cd9074e2112057c06b036e26bc0d340ada2e61cc405580af22fe361c11582d1168a0762055c2990e621494112917322e214f2052c11f20be34f2051c1df1075025e138875e811328cc47c809f137d021632a8a3311f2292450a8ced137d01fe65b8f471ae100ce5ae8b590a862d82018c21d0125006e2bc801b0a4a0a84727802f006e09d401880ab00aa097a018c579003604740168525054245b453a803118be1cba018c01b054215e42928e4f005e29d48b680311f4600b41ab803300fe0f5c2bc859f0a26045489b407f97da1cba017c0190165006e004802d054234cc0178139003600bc1508d3300ae076c394807f0032009c0658137037e186c090809680ff0f5c150801b1a6600bc66d80570e5200b42bc80890a5207ac03f829902de47e465583c7057609d48d387850fa629744c083ad09fe37d46f38df11bda310465880851ab1022600d82a11a66015c2bc83d71c8207cc00d82a11a66015402b402f854234cc617802e810f347461e81551bdd006e00d84570e5200b42bc86c90cb60f1c6ed850100eb0a646f8402f8af2115c32d86c9005a066c397401b8e5200b41508d33078e0f5c1508d33005a04e466d802f003605c439480530532376c6a98de919d6036403a80c8805f0a641508d330e5200b41eb857923f204e40b78cdb005e3b5c0df80ef010e45a429483f8805f376c1e382bb234e354c6f4802f011232b2043c2a11dae329a03ac123133a2852017c3c71bb635ca016c2a107ae15e417182e5005e3be472d80a5005a009c2cb81151efa25c43c291f9154900be04380df00120b9416a82e305ba0a841eb8579005e03342cb893b006601d401b8275015901d603a89bd00120b7406680df1182128417282a1005a028c0ed8f12819b037c17282e3054215e47d780cd01ad021e06f82e505c60a840148027010d037e03a8009137a230425082dd054215e422b84f3005e033406f87ff0fae1fcc7e3880881bf0f5c86187550616002414c853c815b149414c80ad0aa9035e577813681733b1c12f407580120b8c1eb8c6f14aa22fc54e827b0f7a047c09190c3126100c60188074816700a48d9807680eb149425a8074815b14940f981cf00eb08a403a40a38b2e08c46ff408982ee0362043c1371f5e01de2cb81f31a6d01d628e851880e30a1c04940699a7a1ef2022c29900890126250830c808b00240228071231601240048cb9008a01c48c58a8904f6321c034858f0b6a190403b90ab029e2af41498f3f0afe01d47ba407784f6002464388ab025e230c1f48f3f1a420d1403ac53d12e22302038c00902e634f4034c00919722a2483180598c56321c2c7404980120a647fd8a8919723e8c29e804911b5011639887eb08221ffa01bcfa301a900be1ee847508d646943ef8f71060e0c2c56e8f9b20223ab41ac85110b26403a015c9bd15d900460c8902c801f048401e400d82763bd437c8044801300240d3858b001a00dc008800f191e049401584f702d600bc467896520c618a434d80df009a06bc1dc848a805f162c01584f702d613c40d38011001e323c0928415005e069c0b584151ac2385a017c8c903422864468402b834e00442c5800f191e04942ba802b005e01a403a8059132625944c89063028e189a02cc1a700e2016203acf7107ba11cc7a28f571d5a12dc80540599336259c6e9827b127e385c150852b082201644cc407187aa287c21b895e80d315cc46488cf11aa235c13d857f0942374c462869702da2342017c58d0b1614e40d38011001e0abc5e7402b802216342c5800f191e16cc67e81a70a720abc0a9400f8aea04ec04482dd05d6003c04340118b16069c034802b083605ac0088069034e00ac20d816b015a16cc2c58575005e02cc2ba858b00d202b401581a7083605ac2d9802f082201c42ba81a7083605ac0178573066a0c9c1988bdd1c2205748d7402f834e106c0b581250246056c1eb88d5119a235c19a832706620edc3928101184e134c623402b80d211ec2c581a70aea00ac2d9816b078e0ee403b853900ea00bc051814c80eb0f1c03b83d7023e09e47c4402b80d201d401540b3876e390c4b14075834e0edc46687a712c500ae056858b00ea00ac17840758b1601a405683310ae6069c2ba807707ae1c946e2802b00ea02cc08f8d791c862322059ccf5064e048c6fc88d509a60402015c087005e062c89d8f2b005502b6034847b0b16069c27b84f102d60f1c20d83b900ee021c18a802e810f03a40444077834e04ec0928cf480eb235c3d3896c80d3162c03a84f701be01d42c584f702d601a40d3804d11a606c475b812320c609ec31386210cc618dc3f78999130e0d9483f833b134a3d0404182191ad501d603481a700ea013446981b11346048c0e2906280eb163403a8f6f0eb6014203ac1a701ea)) (q (ReplayFast.packedGroup 6 0x15f41e880930e6e23dc51c40ab815226f42b68015015602b40af858f0c8202bc5088a00815f15b42c7864120521ea453240ad889a10fc2d0844107c60ea41ac8e5d01a902ae054876107ba112c63b40a98aee4694235847515ba02a400f874f0ba2423a054ce07188502962898bec810b2bcc118801d017602e203cc419081a2c12038c7bd0ab61e3a035c2dd0ec1016602c8a3f157a43f44cb40078b2e44e425384cd0aee3da41588007003e01c42d082ad00f20fdc1f9806b080245da03cc0411cb23ab403540718b2e129c1588007003e05bc89c853b1c1a01c4116808500f201040528913126a23646cf88e480f3165c158826d22720fdc052807880e314ec2538597099a166c2bb8071221a136c1f99078800f129c2cb82e900820dc46c38451099a44e405482ad000d02a625382e9008205bc052c2ad0ee501062bb88fa800f3da4136816f1a16001c6aa8d75014a32bc6cd84e90082067c11980d2814b40cc03cc8e511f2244c49a8c3711b101c6004807100f1028e72c9079050901e62b388dc80e314a40388c710a5201c42b485630ef601e429f82a11a6e2ee203cc2a11a6e159c27785a118e20eac5dc40718ac6393c6c384331f460dc43be406b96c60012034c1e30151016e2b989d0807b15cc838402583be0912007c6db0c46003a011c03d00b60094150807100d201ac03c81db0046078c4cc80571a6620c424c898c80472c5c01188ae80f33ac431586e50b0a0cac2c4841d0f4222ba035c9bd157d01a6038802500d2020c0358de100362aea035c9111dca27cc55d8ab3081e01ac2c44069804a01a40b28c7480d3009403882a115b601a40ed80571a66381c5688a1b189d01a6090802480b700f40048ac100120094571805b04fa01a45828739037224b2034c7f305c6113c58e8f730449016e01280090542295c02d8d3300f1016e004802515c601a45908a5716321b4c34e858f0c562bec1db80a300b62c7467889a0814709f43de811f14ae0a840518b05024e0012051c21b121901a6034807d820a2c7203ccb050b1e190413e81210f7a1ce40ed811f00de24b2034c52505421fcc2bb84a900d2331c16b82e7031101a60b28ac080b724b488a82e3160900f60128009007a2b8c0be8aa704fa016c48b873915a204840ed807c80b705f4703805a807b01a452b803d05be015c0ed86251d622cc45304071844e408a01ec9a113d609c401e88c100f22c8461b8ac080d301a44f589a1163a09c430982190dbe181487f81f91522364485c8b210a760c24765406980d226dc3d04069933627a40ef8b31151900960048a4914ae009407c87890ea2024c20e86ec804b292451480f900d2024c20e85890dc21b8c2d8869b004901a63948a4900d203e2035c6e30d361b842d88a6c80d3292451a84170b121b6c52b85ae80c70aa407f852504ea00bc06a8fe31f3e146a02fc65503c62caa027cdfd09f5011648588d91bb2239201eca91134237644f5400f812643b40384005801e01142248815007a0014461806b0ae61b5435a800f008a11242bc8341118217fc61c8a0306b1011602788b9007a227c002806b0ae603241c2403d801e0ba400784550af2196c45f806b109a001476688c2801f01a402f80051186013c690803d00d60a8c007833b115615cc37886d51f2e19dc34386b502be4104460806308b240dc4598429008a06ac0cb90a5085a042c08885cf1a150116035804f000a230c02f803d1a4222e47cb800f0ae60cec0af806308b240dc45984290de21a6c022848680c701ac00288c300be00f46908f9702be003c19d8d350191017e007800500be27cc3dd80c880bf00144618f1f117d003e02f8219001e22ac00288c300d615cc0318c911041018e0358005118608640d380a3117e27cc03140a39f1a3f246784063800a230c10c804f1172227c8c780631182028c398852f053207dc2d0853d09623362051c50b1a5640f2031c4a50a6233fa02fc06b00be03ac02788b9001e017c0ed82a1115614a412e809500d227cc44f83670cc63f3a02fc06b024204ba007c84d00d6028c007806a809f013c426800500be0f4406480631042227c0358573177d013e002805f07a2032444f88c3014a02ac45f84a3005a013c0838ff68157113c36440a587a222cc031882100d634f40b1812e80c70f44459806311560f54002805f019206ec22982a3113e230c39880a5124211743a18f73118102960278e591fee429484a865c80c7001402f80c900c606ec22982a3113e0b8c0278ff70cba1a04055815f032e04cc0d281a880c7029408f806b00c6057c7d6803c80c730140318005118622fc25181bb08a60a8c02f889f019202b40cc809506d2006c67140ad800a018c45f81bb1186057c0558d5d0d0502ae002805f019222cc217845d018d018e052805f00c5029600288c30376114c151805f113e37340cb809502be029400d88ab0a1222cc064868520f5029615184530376065c0af8005118622fc035884d09d604ba02fc005118601ac02f80a5109a02b405588be815b381c02f40a5837602dc4038ef7151643ca02fc12f014a017a055c3d90079001605588b9015e001445f80ad00d615cc05982e305d2013c44f80c5205d02ce056806980d600f413e8068815f02b4410803d000a22fc290857700d60a845348ae91156030c45940ab800a) (ReplayFast.packedGroup 6 0x13845d88ba516ee0844881400b8aee07bc267800b0a862de4108803b052e2e9a005cbb317462dcc13282110076014c2db85bf0c8e187c8a3800b17523bc45a840518056007c27184e51762150c5db40258056007c012804f968e13845a4854316810096015801f004a2e8c5d284e10a862e9a012c02b099e007c00b85950b2201442708bb11b2a009412f8b771de200ec029804f1755014601584cf003e15dc2af857509ce140418b80170b2a1644012825f1de201445b98ba90076323402940518a862de45d6803b00a6013e76f8ece8057005c2ca8591004a00ac0fb82568057005c0128b6d004f15dc2ba8018804b0154777401f8ac2007c1cf805c803f0094028804f004a007c0138061066200aa029c2110ff100ae18b801717362ddc5d2821101c600ec03985b70c8e3a448a391a317562e2c8a1805300550186192802480a7005c2ca859103a21d64079825f0455009e0128325004d00fe5bb8017173615dc2ca85750b22097c5a98e4d0ec20d8401f4027809e009418b801f002e164c2ca859100c22e6c5bb8ba50422038c01d81310bf216745d58053004d0186267872a80bb0e84201404f8aea15dc5a384fb004a15845968ec50b9d009600f85770aea14045a38b77176a0094027405186622ed2027c00f002e15dc2ca85750af2164418e8b9305e20df412f8b4f0476060a012c5930b2a1644012805302621672015cb910a06019a014caa503dd009e2bb8579058a0db417c40258aee15e41928f04803f015400b85770b2a15e42c881ef115a3dec17c837d0171005e3e78017003e09d44be401f8aee15d40f780071c9a0ab45b74019800e393200bc5770aea13ec1568ba0802739345aa40118022003a000c5750aee07bc2bc829916762dbc0008e4d017a005c10689bd132232944ab40119e423652007c009000e2894007891d00222b640958d25156100460be82e9156200444ec800f123a2894567816b21fa334c0124011944a003c48e85730b1e18ac558911500362b62007cab1001e2bac51287cd02d600440be89f30a522b3c02d81210a5e076c0a5401183da2762007c00f017e05f2007caf11562114c512817d0d9205ac6cf89d88017037407e40078b02006401485290d92001c05a844f0016004424781bd001e3fa425491730d9e2fb2008c01900521b24003801303d202d404d801104060614008801900521b2400384a70c0e002c00981eb03d215dc00f846f0eba032c08d849a803f00a400c86c9000e004c0088e8f016a181c0f4809d050a009c3c280ad22d10046005802900321b24003844f016a14a404d858109fe00441d1858280230b1c2bb84a90a66315405180a48017002c007800708de0c141d1849a801f00a400c8007013a02d41508529037a0ac4042400b8032001c8d9800b037a00da005c019000e46cc028801900521b240038013054215dc15d82750486018a003c019005212e4007800703d207ac819800b004e03441428f3b00fd002e13a8785130231b44a04007801e006400f8e07005209d4364809b1cfe0b7c0058007009e022c2568230801f006401486c9054214a4007801f0702097a007c58100520a844708019005207a4150852901221b24157800f002206dc29e9169121e404c118400f805200640f482a10a520244007823104b61d2463681eb03d20172007c061013606ac014801903b60a8429480910d9215dc254800f08ba006c08e917308b62fbc1f0802b05be102a030c1db0052160400d8a8916623a1a02ec4791281003e030800f0b11013e2c0801f009e45ea014c0190052005402b82e900ba32dc819405d80320b7c01440578a4e114465a846f05560ef2015c5d121f500a6014802b18da39dc060402b805200543b7802b0b0600a2015c0291d7a0ec43cb40298056006400f81db00520264640402b8032007c2bb8f8720aa0f5c72081f4805316048198e191865006600c8761137a0204014903305ba35c2014c0811db900660328019036e0ac40148cbf006d00a60328081003200a415881ab137a162436d86e30d360cf47918093198a28b2014c01b0055006604089bd00ca0a8c04d8019015200a404a80b700d601744b890c918fa14bc2c286db0dc2197c2d88057078a154202ec0cf03ae3f8c2af85a1074e0172035c06508ae00a405b806a80af024c52186551bbe28b2014c065013600a422c845700ee064c02b88ad1e1901de032809b005211640b88bbb00ad00a615186b880330a8c04780290032023403b819881531e1403285810151020603281b900ca1d847d083c3133d01ae02b88ad238101960328581015614ec2578b690281019603580af00ca0e8c697846f215e3a3404040af80ca0c14035c9bd00ca40cc057806b15d902be4de802d15d9019603280ab937a31ba032c9bd016214ec05780ab01663d6c642856d0daa1ad42c78641044211bc03240b38b0240a409440b19d7a02aa057c0ab1d7a26f405790290f5902be29d80ab0c0e167c06a876d00ae3a3c0558607014e0a843c280d50eda015c05785970e7902be12d80ad9a22160a055c17d137a40cc20c90d481530a8c470409b88ea026c05489bd22e631ba04dc9bd015202ac057815f0fb2241404d80ac815f02ac4de80a9015d02ae05589bd01521e44059844b0cb615840c7843f01aa09d4058833d18fd02ce4de80a91402))) (q (q (ReplayFast.packedGroup 6 0x24c0578c87016330cc24240af81260b7400782e90772356c7e280ad84e200d2055c06b002e019c13f91070c6e1bac014c0291ab502a61db8078814b077c031401d87ae148c257801b0039028e6f1805c813f11d4005404f807a390c027409d8c72188c7588a4f1e7d001e003892e804f001c0134059800e0162044c007011101160038044800b001c002409b800e045a04cc007118102460038a16811f001c6ed408b800e34f2042c0070f31020600387ea80ff001c57c407d800e277a03cc007146501de0038afe80e7001c46c406d800e2392035c0071429019e0038a0680cb001c51f4063800e269a030c00713cd017e00389ee80bb001c54c405b800e2ae202ac0071399014e0038a6680a3001c55e404f800e2722023c007122501060038978807f001c4c5403d800e26fa01dc007128d00e600388f8806b001c4ae4033800e265a015c0071255005e0038acb000e0014003865504fa005c0158b27126a048c6ee8289001618a42f68fab02be469423a902120220ea4800402b8e52001c565800707a2002c32a8017126a060458a4017800e26b4003802b006a2c9c00b8b030caa2b2c404812100b6076c02f852f0a52052a015c0070055005e0038acb0caa381c00b8032806b001c1e881b913ea19542388095154626c44d6403393ea009c0f28eb11cbe333432a402b959619544fa81ed13590086010800a80530ba464340278052001452a801b1622049c0134029959229544f88120804f349456440138a561144009402587a2002a000c0010239008e00080fe8043000448c401f8002196a00ec0011d35005e0008c8a8027000472740118896002e004800a801b106c007400b800e292403e8a5700020044294800b054a008c8728587001a2c62008c0110016004c05f847112b627ac5608b21044200440058afb00460ed42f780f1045a3fe46e540139492008c4f58b19007a2682008ca4900fa381c005c0070012002c58e81051491002e004800714922a4413d892d001627ac4d089b1013e2bec16f800f026a01b4002400d80f21212005c009000e002c57d8023125a268400d8b05030e0012005c009000e292449680b516320a84548827b004634cc58280791c2d000e0208002800300042c88595001615dc0f780471ef6072c72b400b801604c40038001002e15dc2ca85750b222dd47268ef504bd002e00085930b2a15e40068591002e1654005825f000e15dc2ba801280173bd4000c00b003e005c2bb85750002133c012802100222ce45c78b7d166617ec74885b7003a0c5c2808b9a803b005c2bb85791ec201cc5b6803500722eec09e8b58802300840128001099e002c00f80170aee16542c8801103de08cc55281c1004e2ccc00e8b8704c618648d0401d802e2ccc2c885950aee07bc55281c1003a08cc5dd84cf0b2615e4014802b00e600e409e8b570b3a00cc1c384df16b500ae2db85bf1d22187c8d0827304c22dea014c5770aea0c5c2808e72804f00942c880170b2a15dc00881ef154a070412d857500420004267800b003e2d0459b854323422d1c5a486030a02137c32883170051008601280010016007c010802700562cec2ba82988057164400b85950aee07bc552801d04b622b45dd85750af22ccc1078b8717161404015824b16ae056c5c4402b862e2e2c26785770af2228477891c117062e1405b8ecf027e19440158b56804f00942c880170b2a15dc005802103de2a9400e825b115a2eec00084cf003e15d42bc8b9716722ccc5cd8501062e464c77891c117322e5405b80271d9e04fc3288b59005717048804027802e15dc2bc815b04962d62012c025039601547bd4025802e00445cd801700222db40058b7d03862ce401d801f16662e5c2ba80210002133c2bb8501062e3d842db8e9103fe2e7426f8297172500462ba800b00420004267801f002e15dc2ca8591004a009c5a08b370a86468c5a38b490c06140400884df0ca20c5c12f8029967a451c59f4027800215d40058021004a133c00f80170aee16542c88b33004e2e1c2a18b8b171a140400884df062e097c5c18f610b6e191c7678ef11709009e000857500160084012803b099e15dc8d185fd1d22170c2db9209062e014c2809195007d0096267800b003e2cd45b58b73070e150c5b88b7709be2de2010c02500422cd41078b6a804308440104025802e2ce45b6820d16f9004600084cf0aee15d428083170022002c00f8017004a2ce45b68b7d166608047b08e4d0afa16dc53f8e910f5d00962678543004e2cd45b58b79070e137c5b840118016007c00b8b41170e2e5c5b98b33041e174c8d140018016007c00b85770aea13ec5a38b9b17622e2c5998263041e150c5db8011062e00943b28bab00522ddc7b085bf0c3e09cc1198000805315dc0f78ec304662d4c6318ebb11d900962ba857709f62ec400b8b9b041e2ccc5c88025038e00a40ed8007118226a47ea86a90c5615d44ae801717363ac41114029804a005c2bb85950aea16445bb825703ce26f4726400b803e005c2bb85950aea16440fc800b09f608245a38b9b176200940148b7704ae084472689451286150c73d4029802e15dc2ca8591039200a2012c577046607bc00b8b9b16ee08d45c8400b8056007c027805100a60094015801f0015014e00f85770aea0c5c2808d94801715dc0f784cf0016) (ReplayFast.packedGroup 6 0x9c6cb803f0066005c00083b70032003417d8663190e000c83f800e800f003400c801b003a001c03f401d8a521b24000800d190e006423d801b0dd618dc340801d0a5e168422e809f1e7e02dc10c90e31a1a1f4c00b87b90101007600083b7001a321c796401b801a321c03280790002006c0068c8700321bac31b86d30c621b5435880bd010a030c033801704fe0a74063829b02be034c10c815080170034643800108f6002c05486d50b6200742d0852f015a152200ec079001a01940008c87003711745fe9016801f012404f818c80170064006800b000e0182005c019001a0164003cd1f0009000e37586370da619cc36a8663016a02e412890171b4223d41c2836b1cfa068c06d845d025a0cec19f846707a61a3400585c302be462405040018006006c01680010a520a8478a81b90182009400c8eb31f5a18a40b086771b1200aa000c003005a006400d827d0ae6000400b8077001e0264006804d000e0d0c1ea80cd00b9001e294801b002e0084003801d00b9003e0068003003600b40268005024e00c43148f3b0cee003a016c0190006006c0008017004e34540318019004a03040dc816300e5000e00080170032000c049805f1b3e018a001c019002e00940018221005a01e401a803902c2143201ac017005a0064110802508a606ec01a8271007a1af430b823f012a013a01ec025002e00b403c8343003208842a980990c0e08b40598dcf055a3722016c0190442030469340038182009400c803d00fa436475983430c4e18840b186b50d0201b428382a308a606ec2ab842b086211740af804a8003000c00c801b000200b4058400180061494020853b1b0e000489940418006006c1508525003200347d1809900ba15fc031809b0f1601ec3178007011a027200dc0910125000e001801b003203047598621005a026401d80bf0c6e009400c8977008900b606080250a76181c2578d27043209bc28f40038126000c0a2803a8007030405f8089001a000a00dc05f014a048400c400389520a0c00140198032016c03580550082006c04c81df04e215cc37e8027008600b455b401b80d6015402081df04e215cc023853b0036343410c8e0e808f01ac02a80410ae6163c3158feb0ab209c436a81df0c2a090435a8017008e0d8c1db850721b2020a027d1531dee02ba023c06b00aa01042b9906e80331efc15080190162181c053878511c1006600c806b00b6005c04183b7008e014c04c804f0cea0014034800d00a101a60938411211236a404b86c9004d014e0238083001a0144035804100a6009c03481270009014e150872d1e7602d404b404780d615cc378858f0cee18ac0068051008e3112027c5b101ce026200ecccf00c5006600c8525003a0314058401d80320034028808300d615cc36986732112001200cc0190037009c065806a8033009402d806b01060edc2b98019015641845f64019804a020c02d83b70082149400c8d8717da026429780ed00a5006601280830676016c1db83650cca1b3481e852f2265003600d808703de006c0048087001a009c00c801d20be02ec047401d8012021c00680270032047c05d872901ad0036027807506f601d4027836d06fa021c00480a30032003482f803b1cf20a6400e8c5701a9003603a804f06fa00240518087003203647308e830019036673b8074801b009c0068e468147013c03a837b0b0d013e03a80190e520f1a006c0050ade1bc4027869b03ca024c01c800d091500a60f28028811f024c051805e80eb01d400480870032140203ac00900e9021e00482990012001400c808720be0ba404783c719d6036461e815b1bdd036600c90a900320024002808720be0ba404783c719d635cc0ac8dee810f002400c872905d2023c1e38ec5000a442414c8086805b14c400b401980120b8c013802d0032391a06bc05f1ba6024a06ac0190a023672069ca5d0b4102b6056803c81a300f404280290076181c65a40cf807a00a40428056819b12943578340808f011c0958050815302a404940cb9b2e0102025c04b08a606ec8a98fc10de502360468f32816b02e478440b1807614a415081b9016a11bc06080251e2a168405882990276330c677842919d20ea4137403b804e00ec065809901821e0404840cb8132128406080250e5200cc1ea8bea8077436406080270132128400c8fd500761a7c34a84d50fda019a01dc02700763c9401a40c985423c72048c1b9017a00e40488c86801f003c1f840c189e61bec004808a81230094004844f003e0302027c03d0122013a05ec011017a1b542d88079004a024c04f8c02818f026485880348187019c8b98099018e01aa05ec01100f201ac01c8161017a03042cb844f00ca030c32a80c50132019c035913d0c7618c4063c78b00690316303826f1b0d030e035907b0d12190489e8066818301ac0b080230d921954013801b00f201941ea8d56817b01ac01c8161002201e43758681003602dc032802314ed00460358039003e00440b08f3100cd003e20a800e81770ee400740b9881a003a05bc42708b502ce213835a8163109c0b740af884e05c2005c445001502ae1aa800a812f1134005404987ba002a017c2a1005d00a604b80290126012400780af0161012604c804905be009a024c0490069025e0558233095e02cc16f8d5b006a006404b40b3801e)) (q (ReplayFast.packedGroup 2 0xc0098ebd08de1db400a8a5d00ae00ea001c0050006049c692812701061044038400380b20184001808b1a4a0142001c00113e6009c00080511a4a0484550811f03b600a431b806f00c10006005800d190e006400d86d30dd6397c31b8001004600bc01b82751d623cfc0ed82190191000600d800d000e) (ReplayFast.packedGroup 0 0x2400680050006000406780d0800b000c000801f190e116400840038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26872 : (runProg 6 (evenMask 217) (s26872,get4 s26872 0) p26872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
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
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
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
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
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
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have good : Claims4 f s26872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4676,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R (R Z5321 u90 90) u91 91),Z941,Z941⟩,⟨(R u107 Z2233 107),Z6780,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3505⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4820 u76 76) u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1253 57),(R Z5466 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2463,(R Z6922 u28 28),Z2463,Z2463⟩,Z3733⟩,⟨⟨Z386,(R Z4958 u91 91),Z386,Z386⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z7189,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3966⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5132 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1968 98),(R Z6410 u28 28),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3071,(R Z7497 u108 108),Z3071,Z3071⟩,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4749 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5358 u90 90),Z1032,Z1032⟩,⟨(R Z2264 u43 43),(R Z6808 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3563⟩,⟨⟨Z268,(R Z4860 u76 76),Z268,Z268⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5501 u91 91),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u57 Z2509 57),(R Z6967 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3776⟩,⟨⟨Z447,Z5013,Z447,Z447⟩,⟨(R (R Z1839 u34 34) u52 52),Z5833,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u126 Z2803 126),(R Z7254 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5170 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2012 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7557 u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4770 u76 76) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5390 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2345 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3596⟩,⟨⟨Z298,(R Z4896 u76 76),Z298,Z298⟩,⟨(R u1 Z1674 1),(R Z5564 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2587,Z7055,Z2587,Z2587⟩,Z3824⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5066 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨(R (R Z2874 u87 87) u120 120),(R Z7318 u52 52),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,Z4084⟩,⟨⟨Z811,(R Z5210 u91 91),Z811,Z811⟩,⟨Z2067,Z6717,Z2067,Z2067⟩,⟨Z3359,(R Z7616 u52 52),Z3359,Z3359⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4795 u76 76) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5423 u91 91) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2423 u43 43),Z6890,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3674⟩,⟨⟨(R u7 Z339 7),Z4927,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u98 Z1751 98),Z5683,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2646,(R Z7097 u28 28),Z2646,Z2646⟩,Z3862⟩,⟨⟨Z609,(R (R Z5090 u84 84) u91 91),Z609,Z609⟩,⟨Z1924,Z6166,Z1924,Z1924⟩,⟨(R u121 Z2952 121),Z7400,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4166 u84 84)⟩,⟨⟨Z877,Z5270,Z877,Z877⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6749,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3427,(R Z7723 u108 108),Z3427,Z3427⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5328 u90 90) u93 93),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6787,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3515⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4838 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5471 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6932,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3741⟩,⟨⟨(R u1 Z398 1),(R Z4962 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1794,Z5769,Z1794,Z1794⟩,⟨(R (R Z2741 u54 54) u61 61),Z7203,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z683,(R Z5143 u84 84),Z683,Z683⟩,⟨(R u7 Z1981 7),(R Z6434 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7508 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1056,(R Z5365 u90 90),Z1056,Z1056⟩,⟨Z2310,(R Z6814 u108 108),Z2310,Z2310⟩,Z3569⟩,⟨⟨Z284,(R Z4864 u76 76),Z284,Z284⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5525 u93 93),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u121 Z2538 121),(R Z6988 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3783⟩,⟨⟨Z458,Z5017,Z458,Z458⟩,⟨(R u98 Z1848 98),Z5855,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u126 Z2816 126),(R Z7283 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4024 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5181 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2019 71),Z6654,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z7581,Z3322,Z3322⟩,(R Z4342 u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4778 u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1112,(R Z5395 u90 90),Z1112,Z1112⟩,⟨(R u126 Z2380 126),(R Z6865 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨(R u7 Z317 7),(R (R Z4906 u84 84) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5575 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2598 98),Z7068,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3829⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z5073 u84 84) u90 90) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1894,Z6026,Z1894,Z1894⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7330 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4116⟩,⟨⟨(R u65 Z840 65),(R Z5220 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2078,(R Z6721 u28 28),Z2078,Z2078⟩,⟨Z3382,Z7637,Z3382,Z3382⟩,Z4494⟩⟩,⟨⟨⟨Z141,(R (R Z4802 u76 76) u91 91),Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5443 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2428 107),Z6896,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3690⟩,⟨⟨(R u7 Z343 7),(R (R Z4938 u90 90) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u98 Z1755 98),Z5689,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2661 u123 123),(R Z7131 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3868⟩,⟨⟨Z632,(R (R Z5095 u84 84) u91 91),Z632,Z632⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R Z6310 u28 28),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7413 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4176 u84 84)⟩,⟨⟨Z897,Z5286,Z897,Z897⟩,⟨Z2140,(R Z6754 u28 28),Z2140,Z2140⟩,⟨Z3445,(R Z7754 u28 28),Z3445,Z3445⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4736 u76 76) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R (R Z5334 u90 90) u93 93),Z982,Z982⟩,⟨Z2255,Z6795,Z2255,Z2255⟩,Z3524⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4843 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5486 u91 91),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2489,Z6940,Z2489,Z2489⟩,Z3754⟩,⟨⟨(R u65 Z422 65),(R Z4971 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u107 Z1805 107),Z5777,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2757,Z7220,Z2757,Z2757⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z693,(R Z5151 u84 84),Z693,Z693⟩,⟨(R u7 Z1990 7),(R Z6486 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z7518 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4760 u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z5369 u90 90),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6829 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3575⟩,⟨⟨Z289,(R Z4878 u76 76),Z289,Z289⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5530 u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u121 Z2548 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3789⟩,⟨⟨Z462,Z5045,Z462,Z462⟩,⟨(R u98 Z1856 98),Z5966,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u56 Z2826 56),(R Z7297 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4044 u76 76)⟩,⟨⟨Z780,(R Z5196 u90 90),Z780,Z780⟩,⟨Z2030,(R Z6682 u52 52),Z2030,Z2030⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩,(R Z4354 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R Z5401 u90 90),Z1119,Z1119⟩,⟨(R u126 Z2388 126),Z6877,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3651⟩,⟨⟨(R u71 Z326 71),(R Z4913 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1703 65),Z5664,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z7075,Z2630,Z2630⟩,Z3837⟩,⟨⟨Z551,(R (R Z5078 u84 84) u90 90),Z551,Z551⟩,⟨Z1900,Z6082,Z1900,Z1900⟩,⟨(R u57 Z2939 57),(R Z7356 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u65 Z849 65),Z5250,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2082 u120 120),Z6732,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3388,(R Z7647 u28 28),Z3388,Z3388⟩,Z4530⟩⟩,⟨⟨⟨Z163,(R (R Z4807 u76 76) u91 91),Z163,Z163⟩,⟨(R u56 Z1195 56),(R Z5448 u91 91),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u127 Z2435 127),Z6900,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3708⟩,⟨⟨(R u71 Z363 71),(R Z4945 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u98 Z1759 98),Z5703,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2694,Z7153,Z2694,Z2694⟩,Z3876⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5103 u84 84) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u98 Z1955 98),Z6374,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4196 u91 91)⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6762 u52 52),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3469,(R (R Z7761 u28 28) u52 52),Z3469,Z3469⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4744 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5353 u90 90),Z1023,Z1023⟩,⟨Z2259,Z6801,Z2259,Z2259⟩,Z3545⟩,⟨⟨Z263,(R Z4852 u76 76),Z263,Z263⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5492 u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2504 u128 128),Z6954,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3760⟩,⟨⟨(R u65 Z430 65),Z4995,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1823,Z5821,Z1823,Z1823⟩,⟨(R Z2767 u125 125),(R Z7244 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z702,(R Z5165 u84 84),Z702,Z702⟩,⟨(R u7 Z1996 7),(R Z6518 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),(R Z7526 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4764 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5376 u90 90),Z1082,Z1082⟩,⟨Z2334,(R Z6841 u28 28),Z2334,Z2334⟩,Z3591⟩,⟨⟨Z294,(R Z4887 u76 76),Z294,Z294⟩,⟨(R u96 Z1649 96),(R Z5540 u93 93),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z7040,Z2560,Z2560⟩,Z3805⟩,⟨⟨(R Z488 u76 76),(R (R Z5058 u84 84) u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1869 u108 108),Z5986,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2851 u63 63),Z7307,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4060 u90 90)⟩,⟨⟨Z799,(R Z5201 u90 90),Z799,Z799⟩,⟨(R u56 Z2047 56),Z6713,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3352,(R (R Z7595 u28 28) u52 52),Z3352,Z3352⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4791 u76 76) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R Z5410 u90 90),Z1125,Z1125⟩,⟨(R u126 Z2394 126),Z6886,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3665⟩,⟨⟨(R u7 Z335 7),(R Z4919 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u98 Z1743 98),Z5670,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2638 u52 52),Z7084,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3858⟩,⟨⟨Z559,(R (R Z5083 u84 84) u90 90),Z559,Z559⟩,⟨Z1920,Z6126,Z1920,Z1920⟩,⟨(R u57 Z2946 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5256,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2115 121),Z6737,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R (R Z7695 u28 28) u52 52),Z3415,Z3415⟩,Z4558⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4815 u76 76) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R Z5454 u91 91),Z1235,Z1235⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6906,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3715⟩,⟨⟨(R u71 Z367 71),(R Z4950 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u98 Z1763 98),Z5715,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2713 u120 120),(R Z7169 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3881⟩,⟨⟨Z657,(R (R Z5113 u84 84) u93 93),Z657,Z657⟩,⟨(R u98 Z1961 98),Z6398,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7470 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4224⟩,⟨⟨Z917,(R (R Z5316 u90 90) u91 91),Z917,Z917⟩,⟨(R Z2185 u108 108),Z6768,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3495,(R Z7823 u108 108),Z3495,Z3495⟩,Z4658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5322 u90 90) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6782,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3506⟩,⟨⟨Z194,(R (R Z4821 u76 76) u93 93),Z194,Z194⟩,⟨(R u57 Z1254 57),(R Z5467 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2472,Z6925,Z2472,Z2472⟩,Z3737⟩,⟨⟨Z387,(R Z4959 u91 91),Z387,Z387⟩,⟨(R Z1790 u43 43),Z5748,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2719,(R Z7192 u28 28),Z2719,Z2719⟩,(R Z3974 u76 76)⟩,⟨⟨Z679,(R Z5136 u84 84),Z679,Z679⟩,⟨(R u98 Z1969 98),Z6422,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7499 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4751 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5359 u90 90),Z1044,Z1044⟩,⟨(R Z2266 u43 43),Z6811,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3564⟩,⟨⟨Z269,(R Z4861 u76 76),Z269,Z269⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5504 u91 91),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u57 Z2512 57),Z6976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3778⟩,⟨⟨Z452,Z5014,Z452,Z452⟩,⟨(R (R Z1844 u34 34) u52 52),Z5838,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u126 Z2806 126),Z7273,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5172 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2013 71),Z6634,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,(R Z7559 u52 52),Z3318,Z3318⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4772 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1103,(R Z5391 u90 90),Z1103,Z1103⟩,⟨(R Z2346 u125 125),(R Z6847 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3613⟩,⟨⟨(R u7 Z304 7),(R Z4899 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5566 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2589 98),(R Z7058 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3826⟩,⟨⟨Z493,(R Z5067 u84 84),Z493,Z493⟩,⟨Z1879,(R Z6013 u108 108),Z1879,Z1879⟩,⟨(R u56 Z2888 56),(R Z7322 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4092⟩,⟨⟨(R u1 Z814 1),(R Z5212 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2071,Z6718,Z2071,Z2071⟩,⟨Z3373,(R Z7619 u108 108),Z3373,Z3373⟩,Z4485⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4797 u76 76) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5424 u91 91) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2425 u63 63),(R Z6891 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3675⟩,⟨⟨(R u7 Z340 7),Z4931,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u98 Z1752 98),Z5685,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2649,Z7102,Z2649,Z2649⟩,Z3863⟩,⟨⟨Z615,(R (R Z5091 u84 84) u91 91),Z615,Z615⟩,⟨Z1928,Z6245,Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z7406,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4168 u84 84)⟩,⟨⟨Z879,Z5271,Z879,Z879⟩,⟨(R u121 Z2126 121),Z6750,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7749 u28 28),Z3430,Z3430⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4733 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R (R Z5329 u90 90) u93 93),Z971,Z971⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6789 u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3517⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1312 u28 28),(R Z5481 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6933,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3750⟩,⟨⟨(R u65 Z415 65),(R Z4964 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u107 Z1796 107),Z5770,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7204,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3982 u76 76)⟩,⟨⟨Z687,(R Z5146 u84 84),Z687,Z687⟩,⟨(R u7 Z1984 7),(R Z6442 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z7512 u28 28),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4756 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5366 u90 90),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6816 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3570⟩,⟨⟨Z285,(R Z4866 u76 76),Z285,Z285⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5526 u93 93),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u121 Z2541 121),(R Z6994 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3784⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨Z1850,Z5858,Z1850,Z1850⟩,⟨(R u126 Z2818 126),(R Z7287 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4026 u76 76)⟩,⟨⟨Z758,(R Z5185 u84 84),Z758,Z758⟩,⟨(R u71 Z2021 71),(R Z6666 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3323,(R Z7584 u108 108),Z3323,Z3323⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4779 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,(R Z5397 u90 90),Z1113,Z1113⟩,⟨(R u126 Z2382 126),(R Z6870 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨(R u71 Z318 71),(R Z4909 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1698 65),(R Z5582 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u98 Z2602 98),Z7069,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3830⟩,⟨⟨Z547,(R (R (R Z5074 u84 84) u90 90) u93 93),Z547,Z547⟩,⟨Z1895,Z6029,Z1895,Z1895⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7333 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5223 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2079 u120 120),Z6724,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3384,Z7638,Z3384,Z3384⟩,Z4500⟩⟩,⟨⟨⟨Z160,(R (R Z4803 u76 76) u91 91),Z160,Z160⟩,⟨(R u7 Z1148 7),(R Z5444 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u127 Z2430 127),(R Z6897 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3691⟩,⟨⟨(R u7 Z344 7),(R Z4940 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u98 Z1756 98),Z5691,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2663 u123 123),(R Z7132 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3873⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5096 u84 84) u91 91),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z6350,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7416,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R Z4182 u84 84)⟩,⟨⟨Z909,Z5290,Z909,Z909⟩,⟨(R (R Z2157 u34 34) u46 46),Z6757,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3454,(R (R Z7755 u28 28) u108 108),Z3454,Z3454⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4737 u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5336 u90 90) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2256,(R Z6796 u28 28),Z2256,Z2256⟩,Z3530⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4844 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5488 u91 91),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2495,(R Z6942 u108 108),Z2495,Z2495⟩,Z3756⟩,⟨⟨(R u65 Z424 65),(R Z4977 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u107 Z1808 107),Z5781,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2758,(R Z7223 u108 108),Z2758,Z2758⟩,(R (R Z3990 u76 76) u91 91)⟩,⟨⟨Z699,(R Z5152 u84 84),Z699,Z699⟩,⟨(R u7 Z1992 7),Z6506,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),(R Z7520 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4761 u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5371 u90 90),Z1076,Z1076⟩,⟨Z2323,Z6832,Z2323,Z2323⟩,Z3577⟩,⟨⟨Z290,(R Z4881 u76 76),Z290,Z290⟩,⟨(R u96 Z1643 96),(R Z5534 u93 93),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2550 121),Z7017,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3792⟩,⟨⟨Z473,Z5049,Z473,Z473⟩,⟨(R u98 Z1857 98),Z5970,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2829 56),Z7300,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4050 u84 84)⟩,⟨⟨(R Z782 u32 32),(R Z5197 u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2041,Z6686,Z2041,Z2041⟩,⟨Z3337,(R Z7592 u28 28),Z3337,Z3337⟩,(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4787 u76 76) u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1121,(R Z5404 u90 90),Z1121,Z1121⟩,⟨(R u126 Z2390 126),(R (R Z6879 u52 52) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3653⟩,⟨⟨(R u71 Z329 71),(R Z4914 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1704 65),Z5665,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7076,Z2632,Z2632⟩,Z3839⟩,⟨⟨Z553,(R (R Z5080 u84 84) u90 90),Z553,Z553⟩,⟨Z1905,(R Z6094 u52 52),Z1905,Z1905⟩,⟨(R u57 Z2940 57),(R Z7357 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5251,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2083,Z6733,Z2083,Z2083⟩,⟨Z3390,(R (R Z7650 u28 28) u52 52),Z3390,Z3390⟩,Z4532⟩⟩,⟨⟨⟨Z164,(R (R Z4809 u76 76) u91 91),Z164,Z164⟩,⟨(R Z1203 u32 32),(R Z5449 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2438 107),Z6901,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3710⟩,⟨⟨(R u71 Z364 71),(R Z4946 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u98 Z1760 98),Z5709,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2695,(R Z7154 u108 108),Z2695,Z2695⟩,Z3877⟩,⟨⟨Z652,(R (R Z5105 u84 84) u93 93),Z652,Z652⟩,⟨(R u98 Z1956 98),Z6382,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4208⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5305,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z2167 98),Z6764,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3470,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3470,Z3470⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4745 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5355 u90 90),Z1025,Z1025⟩,⟨Z2260,(R Z6802 u108 108),Z2260,Z2260⟩,Z3546⟩,⟨⟨Z264,(R Z4853 u76 76),Z264,Z264⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5494 u91 91),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6955 u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3762⟩,⟨⟨(R u65 Z431 65),Z4996,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1825,Z5823,Z1825,Z1825⟩,⟨(R Z2769 u125 125),(R Z7250 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4002 u76 76)⟩,⟨⟨Z703,(R Z5166 u84 84),Z703,Z703⟩,⟨(R u7 Z1997 7),(R Z6526 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3209 126),(R (R Z7527 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4316 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4766 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5377 u90 90),Z1088,Z1088⟩,⟨Z2336,(R Z6842 u28 28),Z2336,Z2336⟩,Z3593⟩,⟨⟨Z295,(R Z4889 u76 76),Z295,Z295⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5543 u93 93),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),(R Z7043 u28 28),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3806⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5062 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1871,(R Z5990 u28 28),Z1871,Z1871⟩,⟨(R u127 Z2862 127),Z7309,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u96 Z800 96),(R Z5202 u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z2052,Z6714,Z2052,Z2052⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4792 u76 76) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R Z5413 u90 90),Z1126,Z1126⟩,⟨Z2396,Z6887,Z2396,Z2396⟩,Z3670⟩,⟨⟨(R u7 Z336 7),(R Z4921 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u98 Z1746 98),Z5680,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2640,Z7090,Z2640,Z2640⟩,Z3859⟩,⟨⟨Z561,(R (R Z5084 u84 84) u90 90),Z561,Z561⟩,⟨Z1921,Z6142,Z1921,Z1921⟩,⟨(R u57 Z2947 57),Z7377,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4152 u84 84)⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨(R u121 Z2119 121),(R Z6738 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3422,(R Z7696 u28 28),Z3422,Z3422⟩,Z4560⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4816 u76 76) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5457 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,Z3725⟩,⟨⟨(R u71 Z368 71),(R Z4954 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u98 Z1764 98),Z5730,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7176,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3895 u76 76)⟩,⟨⟨Z663,(R Z5128 u84 84),Z663,Z663⟩,⟨(R u98 Z1962 98),Z6402,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z3020 57),Z7490,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4228⟩,⟨⟨Z926,(R (R Z5317 u90 90) u91 91),Z926,Z926⟩,⟨(R u107 Z2226 107),(R Z6769 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3498,(R Z7825 u52 52),Z3498,Z3498⟩,Z4660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5323 u90 90) u91 91),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6783 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3509⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4822 u76 76) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z5468 u91 91),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6926,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u1 Z389 1),(R Z4960 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1791 u43 43),Z5766,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,Z7195,Z2735,Z2735⟩,(R Z3976 u76 76)⟩,⟨⟨Z680,(R Z5138 u84 84),Z680,Z680⟩,⟨Z1974,Z6426,Z1974,Z1974⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7502 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z5361 u90 90),Z1046,Z1046⟩,⟨(R Z2267 u43 43),Z6812,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3566⟩,⟨⟨Z270,(R Z4862 u76 76),Z270,Z270⟩,⟨(R u126 Z1546 126),(R Z5522 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z6978 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3780⟩,⟨⟨Z453,Z5015,Z453,Z453⟩,⟨(R u98 Z1845 98),Z5845,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u126 Z2807 126),(R Z7274 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4020 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5174 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),(R Z6646 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4774 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R Z5392 u90 90),Z1105,Z1105⟩,⟨(R Z2347 u125 125),Z6863,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z306 7),(R Z4904 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5567 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2590,Z7062,Z2590,Z2590⟩,Z3827⟩,⟨⟨Z514,(R Z5068 u84 84),Z514,Z514⟩,⟨Z1888,(R Z6014 u108 108),Z1888,Z1888⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7325,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,Z4094⟩,⟨⟨(R u1 Z817 1),(R Z5215 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2074,Z6719,Z2074,Z2074⟩,⟨Z3375,(R Z7623 u108 108),Z3375,Z3375⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5425 u91 91) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6894,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3677⟩,⟨⟨(R u7 Z341 7),Z4935,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u98 Z1753 98),Z5687,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2658,(R Z7103 u108 108),Z2658,Z2658⟩,Z3864⟩,⟨⟨Z618,(R (R Z5092 u84 84) u91 91),Z618,Z618⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z6266,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7407 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4170 u84 84)⟩,⟨⟨Z882,Z5272,Z882,Z882⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R (R Z7750 u28 28) u108 108),Z3441,Z3441⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4734 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5330 u90 90) u93 93),Z973,Z973⟩,⟨Z2253,Z6793,Z2253,Z2253⟩,Z3519⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4841 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5482 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2482,(R Z6936 u28 28),Z2482,Z2482⟩,Z3752⟩,⟨⟨(R u65 Z418 65),(R Z4967 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1797,Z5772,Z1797,Z1797⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7211 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3984 u76 76)⟩,⟨⟨Z689,(R Z5149 u84 84),Z689,Z689⟩,⟨(R u7 Z1986 7),Z6446,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),Z7515,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z5367 u90 90),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6818,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3572⟩,⟨⟨Z287,(R Z4876 u76 76),Z287,Z287⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5527 u93 93),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u121 Z2542 121),(R Z6996 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3786⟩,⟨⟨Z460,Z5034,Z460,Z460⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨(R Z2821 u120 120),Z7293,(R Z2821 u120 120),(R Z2821 u120 120)⟩,(R Z4030 u76 76)⟩,⟨⟨Z771,(R Z5188 u84 84),Z771,Z771⟩,⟨(R u71 Z2022 71),Z6670,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R Z7586 u52 52),Z3326,Z3326⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4782 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5398 u90 90),Z1114,Z1114⟩,⟨(R u126 Z2384 126),(R Z6874 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩,⟨⟨(R u71 Z319 71),(R Z4910 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1700 65),Z5658,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z7071,Z2608,Z2608⟩,Z3831⟩,⟨⟨Z548,(R (R Z5076 u84 84) u90 90),Z548,Z548⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z7346,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5233 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2080 u120 120),(R Z6727 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3385,(R Z7639 u108 108),Z3385,Z3385⟩,Z4508⟩⟩,⟨⟨⟨Z161,(R (R Z4805 u76 76) u91 91),Z161,Z161⟩,⟨Z1182,(R Z5446 u91 91),Z1182,Z1182⟩,⟨(R u107 Z2432 107),Z6898,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3692⟩,⟨⟨(R u71 Z361 71),(R Z4942 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u98 Z1757 98),Z5694,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2664 u123 123),(R (R Z7133 u28 28) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3874⟩,⟨⟨(R Z647 u79 79),(R (R Z5097 u84 84) u91 91),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u98 Z1951 98),Z6358,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7419 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5292,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z2159 u46 46),Z6759,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3456,(R (R Z7757 u28 28) u52 52),Z3456,Z3456⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4739 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5338 u90 90) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2257,Z6799,Z2257,Z2257⟩,Z3531⟩,⟨⟨Z247,(R Z4845 u76 76),Z247,Z247⟩,⟨(R Z1365 u28 28),(R Z5489 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6948,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3757⟩,⟨⟨(R u65 Z427 65),Z4992,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1814,Z5784,Z1814,Z1814⟩,⟨Z2761,Z7227,Z2761,Z2761⟩,(R (R Z3992 u76 76) u91 91)⟩,⟨⟨Z700,(R Z5153 u84 84),Z700,Z700⟩,⟨(R u7 Z1993 7),Z6510,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),(R Z7524 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4762 u76 76) u84 84),Z35,Z35⟩,⟨Z1077,(R Z5374 u90 90),Z1077,Z1077⟩,⟨Z2330,(R Z6835 u108 108),Z2330,Z2330⟩,Z3579⟩,⟨⟨Z291,(R Z4883 u76 76),Z291,Z291⟩,⟨(R u96 Z1644 96),(R Z5535 u93 93),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2551 121),Z7037,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨Z484,Z5052,Z484,Z484⟩,⟨(R u98 Z1860 98),Z5974,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u56 Z2832 56),Z7301,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4052 u84 84)⟩,⟨⟨(R Z783 u32 32),(R Z5198 u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u56 Z2042 56),(R (R Z6694 u52 52) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3339,(R (R Z7593 u28 28) u108 108),Z3339,Z3339⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4788 u76 76) u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1123,(R Z5406 u90 90),Z1123,Z1123⟩,⟨(R u126 Z2391 126),Z6884,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3658⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4915 u84 84),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u98 Z1740 98),Z5666,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2635 u52 52),(R Z7078 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3840⟩,⟨⟨Z555,(R (R Z5081 u84 84) u90 90),Z555,Z555⟩,⟨Z1914,Z6114,Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4144 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z6734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,(R Z7678 u108 108),Z3412,Z3412⟩,Z4540⟩⟩,⟨⟨⟨Z165,(R (R Z4811 u76 76) u91 91),Z165,Z165⟩,⟨(R u96 Z1222 96),(R Z5450 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6903,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3712⟩,⟨⟨(R u71 Z365 71),(R Z4947 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u98 Z1761 98),Z5710,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2700,(R Z7163 u108 108),Z2700,Z2700⟩,Z3878⟩,⟨⟨Z653,(R (R Z5108 u84 84) u93 93),Z653,Z653⟩,⟨(R u98 Z1957 98),(R Z6386 u108 108),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7449 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4212⟩,⟨⟨(R Z915 u90 90),Z5308,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z2171 98),Z6765,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3471,(R (R Z7766 u28 28) u52 52),Z3471,Z3471⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4746 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1028,(R Z5356 u90 90),Z1028,Z1028⟩,⟨Z2261,(R Z6804 u52 52),Z2261,Z2261⟩,Z3547⟩,⟨⟨Z266,(R Z4854 u76 76),Z266,Z266⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5497 u91 91),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6961 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3763⟩,⟨⟨Z436,Z5000,Z436,Z436⟩,⟨Z1827,Z5826,Z1827,Z1827⟩,⟨(R Z2770 u125 125),(R Z7252 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4004 u76 76)⟩,⟨⟨Z704,(R Z5167 u84 84),Z704,Z704⟩,⟨(R u71 Z2007 71),Z6530,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7529 u28 28) u52 52),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4768 u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5378 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2342 u125 125),(R Z6843 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3594⟩,⟨⟨Z296,(R Z4890 u76 76),Z296,Z296⟩,⟨Z1659,(R Z5549 u93 93),Z1659,Z1659⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7049 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3809⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5063 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1873,Z6002,Z1873,Z1873⟩,⟨(R u127 Z2865 127),(R Z7310 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u96 Z804 96),(R Z5204 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2058,Z6715,Z2058,Z2058⟩,⟨Z3355,Z7613,Z3355,Z3355⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4793 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z5419 u91 91) u93 93),Z1127,Z1127⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,Z3671⟩,⟨⟨(R u7 Z337 7),(R Z4922 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u98 Z1749 98),Z5681,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2642,(R Z7091 u108 108),Z2642,Z2642⟩,Z3860⟩,⟨⟨Z564,(R (R Z5086 u84 84) u90 90),Z564,Z564⟩,⟨Z1922,Z6150,Z1922,Z1922⟩,⟨(R (R u57 Z2948 57) u61 61),Z7378,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4158 u84 84)⟩,⟨⟨Z866,Z5261,Z866,Z866⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6743,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3424,Z7713,Z3424,Z3424⟩,Z4562⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4818 u76 76) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1242 57),(R Z5458 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2459,Z6919,Z2459,Z2459⟩,Z3727⟩,⟨⟨(R u71 Z369 71),(R Z4955 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1765,Z5733,Z1765,Z1765⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7178 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5130 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u98 Z1963 98),Z6406,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4248⟩,⟨⟨Z928,(R (R Z5319 u90 90) u91 91),Z928,Z928⟩,⟨(R u107 Z2228 107),Z6772,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3500,(R (R Z7844 u52 52) u108 108),Z3500,Z3500⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4704,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R (R Z5325 u90 90) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6786,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3512⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4824 u76 76) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5469 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6928 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3739⟩,⟨⟨(R u1 Z392 1),(R Z4961 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u107 Z1793 107),Z5768,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7198 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z681,(R Z5141 u84 84),Z681,Z681⟩,⟨Z1977,Z6430,Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),Z7505,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4276 u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4753 u76 76) u84 84) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5363 u90 90),Z1049,Z1049⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,Z3568⟩,⟨⟨Z272,(R Z4863 u76 76),Z272,Z272⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5524 u93 93),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u121 Z2535 121),Z6985,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3782⟩,⟨⟨Z456,Z5016,Z456,Z456⟩,⟨(R u98 Z1847 98),Z5848,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 Z2815 126),Z7275,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5176 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2018 71),Z6650,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4777 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5393 u90 90),Z1108,Z1108⟩,⟨(R u126 Z2377 126),Z6864,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3642⟩,⟨⟨(R u7 Z314 7),(R (R Z4905 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5570 u93 93),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2596 98),(R Z7064 u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3828⟩,⟨⟨(R Z515 u43 43),(R Z5071 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1893,(R Z6022 u52 52),Z1893,Z1893⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7328 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4108⟩,⟨⟨(R u1 Z823 1),(R Z5216 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2077 u120 120),Z6720,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3380,(R Z7633 u28 28),Z3380,Z3380⟩,Z4492⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4801 u76 76) u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5429 u91 91) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6895,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3689⟩,⟨⟨(R u7 Z342 7),(R (R Z4937 u90 90) u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u98 Z1754 98),Z5688,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2660 u123 123),(R Z7124 u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3866⟩,⟨⟨Z621,(R (R Z5094 u84 84) u91 91),Z621,Z621⟩,⟨(R (R Z1948 u46 46) u54 54),Z6273,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z7412,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4172 u84 84)⟩,⟨⟨Z887,Z5275,Z887,Z887⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,⟨Z3443,(R (R Z7752 u28 28) u52 52),Z3443,Z3443⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4735 u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5333 u90 90) u93 93),Z976,Z976⟩,⟨Z2254,Z6794,Z2254,Z2254⟩,Z3521⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4842 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5483 u91 91),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2484,Z6939,Z2484,Z2484⟩,Z3753⟩,⟨⟨(R u65 Z421 65),(R Z4969 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u107 Z1799 107),Z5774,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2748,(R Z7217 u28 28),Z2748,Z2748⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z692,(R Z5150 u84 84),Z692,Z692⟩,⟨(R u7 Z1987 7),Z6450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7517,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4758 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u93 93),(R Z5368 u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6819 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3574⟩,⟨⟨Z288,(R Z4877 u76 76),Z288,Z288⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5528 u93 93),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u121 Z2544 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3787⟩,⟨⟨Z461,Z5040,Z461,Z461⟩,⟨Z1854,Z5962,Z1854,Z1854⟩,⟨Z2825,Z7294,Z2825,Z2825⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z779 u32 32),(R (R Z5193 u90 90) u91 91),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u71 Z2023 71),(R Z6673 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3331,(R Z7590 u28 28),Z3331,Z3331⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4784 u76 76) u90 90) u91 91),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1118,(R Z5399 u90 90),Z1118,Z1118⟩,⟨(R u126 Z2386 126),(R Z6876 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3649⟩,⟨⟨(R u71 Z322 71),(R Z4911 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z1701 65),Z5661,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7072 u28 28),Z2613,Z2613⟩,Z3833⟩,⟨⟨Z550,(R (R Z5077 u84 84) u90 90),Z550,Z550⟩,⟨Z1899,Z6074,Z1899,Z1899⟩,⟨(R u57 Z2936 57),(R Z7355 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5248,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2081 u120 120),Z6731,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3386,(R Z7646 u28 28),Z3386,Z3386⟩,Z4528⟩⟩,⟨⟨⟨Z162,(R (R Z4806 u76 76) u91 91),Z162,Z162⟩,⟨Z1183,(R Z5447 u91 91),Z1183,Z1183⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6899 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3696⟩,⟨⟨(R u71 Z362 71),(R Z4944 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u98 Z1758 98),Z5696,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2665 u123 123),(R Z7134 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3875⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5100 u84 84) u91 91),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1952,(R Z6362 u28 28),Z1952,Z1952⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7437,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4192 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5296,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6760 u108 108),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3458,(R (R Z7759 u28 28) u108 108),Z3458,Z3458⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4743 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5352 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2258,Z6800,Z2258,Z2258⟩,Z3534⟩,⟨⟨Z261,(R Z4847 u76 76),Z261,Z261⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5490 u91 91),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6949 u28 28),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3759⟩,⟨⟨(R u65 Z428 65),Z4994,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1818,Z5817,Z1818,Z1818⟩,⟨(R Z2766 u125 125),Z7241,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z701,(R Z5155 u84 84),Z701,Z701⟩,⟨(R u7 Z1995 7),Z6514,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3207 126),(R Z7525 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4763 u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5375 u90 90),Z1079,Z1079⟩,⟨Z2332,(R Z6837 u52 52),Z2332,Z2332⟩,Z3589⟩,⟨⟨Z293,(R Z4884 u76 76),Z293,Z293⟩,⟨(R u96 Z1646 96),(R Z5536 u93 93),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2556,Z7038,Z2556,Z2556⟩,Z3803⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5057 u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1863,Z5978,Z1863,Z1863⟩,⟨Z2838,(R Z7303 u108 108),Z2838,Z2838⟩,Z4056⟩,⟨⟨(R u96 Z798 96),(R Z5200 u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u56 Z2044 56),(R Z6710 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩,(R Z4382 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4789 u76 76) u90 90),Z88,Z88⟩,⟨Z1124,(R Z5408 u90 90),Z1124,Z1124⟩,⟨(R u126 Z2393 126),Z6885,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨Z334,(R Z4916 u84 84),Z334,Z334⟩,⟨(R u98 Z1741 98),Z5667,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2637 u52 52),Z7082,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3854⟩,⟨⟨Z557,(R (R Z5082 u84 84) u90 90),Z557,Z557⟩,⟨Z1919,Z6118,Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z7359 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5254,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6735,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3413,(R Z7691 u28 28),Z3413,Z3413⟩,Z4548⟩⟩,⟨⟨⟨Z166,(R (R Z4814 u76 76) u93 93),Z166,Z166⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5452 u91 91),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u127 Z2441 127),Z6905,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3713⟩,⟨⟨(R u71 Z366 71),(R Z4948 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u98 Z1762 98),Z5712,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2706,(R Z7165 u52 52),Z2706,Z2706⟩,Z3879⟩,⟨⟨Z654,(R (R Z5109 u84 84) u93 93),Z654,Z654⟩,⟨Z1959,(R Z6394 u52 52),Z1959,Z1959⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7451 u28 28) u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4216⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5315 u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z2180 98),Z6766,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3472,(R (R Z7768 u28 28) u52 52),Z3472,Z3472⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4747 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1030,(R Z5357 u90 90),Z1030,Z1030⟩,⟨Z2262,Z6807,Z2262,Z2262⟩,Z3550⟩,⟨⟨Z267,(R Z4857 u76 76),Z267,Z267⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5499 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z6964,Z2507,Z2507⟩,Z3775⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨Z1836,Z5830,Z1836,Z1836⟩,⟨(R Z2771 u125 125),(R (R Z7253 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5168 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2010 71),(R Z6542 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7547,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4769 u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5380 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2344 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3595⟩,⟨⟨Z297,(R Z4892 u76 76),Z297,Z297⟩,⟨(R u1 Z1672 1),(R Z5560 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),Z7054,(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3823⟩,⟨⟨(R Z491 u90 90),(R Z5065 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u127 Z2868 127),(R Z7316 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4082⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5206 u90 90),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z2061,Z6716,Z2061,Z2061⟩,⟨Z3357,(R Z7614 u108 108),Z3357,Z3357⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4794 u76 76) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R Z5421 u91 91) u93 93),Z1128,Z1128⟩,⟨(R (R Z2422 u43 43) u63 63),Z6889,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3672⟩,⟨⟨(R u7 Z338 7),(R Z4923 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u98 Z1750 98),Z5682,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2645,Z7096,Z2645,Z2645⟩,Z3861⟩,⟨⟨Z599,(R (R (R Z5088 u84 84) u91 91) u93 93),Z599,Z599⟩,⟨Z1923,(R Z6162 u52 52),Z1923,Z1923⟩,⟨(R u121 Z2951 121),Z7398,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4162 u84 84)⟩,⟨⟨Z875,Z5266,Z875,Z875⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6744 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3425,(R Z7716 u52 52),Z3425,Z3425⟩,Z4564⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4819 u76 76) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5465 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,Z3729⟩,⟨⟨(R u71 Z370 71),(R Z4956 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1787 u43 43),Z5736,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7181,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3914 u91 91)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5131 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1966,(R Z6409 u28 28),Z1966,Z1966⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨Z940,(R (R Z5320 u90 90) u91 91),Z940,Z940⟩,⟨(R u107 Z2230 107),Z6779,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3503,Z4668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26872 ok26872)
