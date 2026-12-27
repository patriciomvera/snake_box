import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s29692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548142603) (lf 1044928582373425178) (lf 90117)) (node (lf 53330676293649) (lf 128653329858588) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512067) (lf 981901279884902464) (lf 13490512067) (lf 13490512067)) (node (lf 131407546245323) (lf 7305604282303086018568) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 900799099506311300) (lf 105565599039499) (lf 7305703376888051138596) (lf 900799099506311300)) (node (lf 1342097980609806346) (lf 109963645616168) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 130305886871749) (lf 1117021365481701472) (lf 130305886871749) (lf 130305886871749)) (node (lf 3350935) (lf 127552476348424) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1117015861950873696) (lf 127558248497246) (lf 5436219409)) (node (lf 3288670225) (lf 864785693166534700) (lf 3288670225) (lf 3288670225)) (node (lf 1728659) (lf 1103472079396962336) (lf 1728659) (lf 1728659)) (node (lf 3211569) (lf 5903633724897170210836) (lf 3211569) (lf 3211569))) (node (node (lf 10404098780955983101962) (lf 14631256088) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953575607) (lf 14630551604) (lf 12953575607) (lf 12953575607)) (node (lf 15101321423) (lf 1103496271069052996) (lf 15101321423) (lf 15101321423)) (node (lf 3441009) (lf 6125039690877872898070) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335431) (lf 116557561364520) (lf 7010501426313609642016) (lf 1335431)) (node (lf 1335331) (lf 7527172387765978988572) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 8265096218100487585864) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 119859653435456) (lf 828759099599880230) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 119860189790248) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 134702523547656) (lf 1695823) (lf 1695823)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 119857236639768) (lf 127556637098054) (lf 10134659219)) (node (lf 20669964324) (lf 9150539918246993887276) (lf 20669964324) (lf 20669964324)) (node (lf 14967005383) (lf 1103496268921569316) (lf 14967005383) (lf 14967005383)) (node (lf 3408193) (lf 6051252713483388846100) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236565) (lf 112156897542168) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 981894682143948854) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 16443572312) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 9059893259) (lf 7674593214670058078230) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 1044931881311010848) (lf 4630618117)) (node (lf 29140078370853) (lf 1053965468576776220) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044945627757707400) (lf 1053958874728136780) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007219) (lf 8191102041038283653128) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 112156897542155) (lf 936839987864404006) (lf 139275)) (node (lf 130303739076749) (lf 14630551592) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 96766418878476) (lf 16040714443) (lf 16040714443)) (node (lf 3244315) (lf 7674566187574735667212) (lf 3244315) (lf 3244315))) (node (node (lf 46732801155093) (lf 94561490010136) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 116560715481140) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332287234073) (lf 1103512761730449446) (lf 53332287234073) (lf 53332287234073)) (node (lf 3342667) (lf 6494001592850987663380) (lf 3342667) (lf 3342667))) (node (node (lf 121506840682637) (lf 128657893621784) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624729795) (lf 918844287629230152) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 7674476113383164837896) (lf 15772442787) (lf 15772442787)) (node (lf 116557292929048) (lf 8191246163922941165590) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 73735) (lf 14630158347) (lf 936836689329520672) (lf 73735)) (node (lf 88859811084653856798556166) (lf 94564711235624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 128657088348244) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1941725) (lf 127555697967112) (lf 1941725) (lf 1941725))) (node (node (lf 1433735) (lf 128657088667732) (lf 891809489148756016) (lf 1433735)) (node (lf 11879702695) (lf 954857684640104492) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 9932832788) (lf 123709085556937) (lf 123709085556937)) (node (lf 3309863) (lf 1044931879968833548) (lf 3309863) (lf 3309863))) (node (node (lf 12282159251) (lf 112155286732824) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454634) (lf 1008916274136809524) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853197) (lf 15570698288) (lf 14832853197) (lf 14832853197)) (node (lf 3490145) (lf 7674737328758622568468) (lf 3490145) (lf 3490145))) (node (node (lf 6375858207) (lf 774704901304713244) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 1035944475010842708) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 6051207670890045292552) (lf 131407277777063) (lf 131407277777063)) (node (lf 85765396856843) (lf 7231862351899992031258) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 155659) (lf 9060122664) (lf 936849887898239002) (lf 155659)) (node (lf 123705863954589) (lf 981884784794320924) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503794375) (lf 1008926176184107072) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962027) (lf 6493974564656153624584) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 106507) (lf 116560715898964) (lf 891813892295540772) (lf 106507)) (node (lf 129204227498147) (lf 123157785346088) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323589) (lf 2007224) (lf 130306155323589) (lf 130306155323589)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 128658296324107) (lf 1044949475510583358) (lf 14026940557)) (node (lf 864788446912544912) (lf 900814490185564204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 12349341728) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424565) (lf 828744804740546580) (lf 3424565) (lf 3424565))) (node (node (lf 102814874558611) (lf 136351925075992) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 1035951066443415604) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 1103496271203270726) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 7231844335302459260950) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 123151745089547) (lf 7674584212968361459744) (lf 1597579)) (node (lf 11208532131) (lf 8486421093999130017820) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039078920) (lf 1035947774485250120) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411994799) (lf 7305649318299359805448) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112709673787525) (lf 1035933474257109003) (lf 1044931881713664038) (lf 112709673787525)) (node (lf 1351106279510458404) (lf 119860458258472) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 1103492968507588616) (lf 7449747535) (lf 7449747535)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 1116978477548142616) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1008900881242652716) (lf 1499191) (lf 1499191)) (node (lf 14899888326) (lf 1103512761596231716) (lf 14899888326) (lf 14899888326)) (node (lf 3522881) (lf 7305631310497920057364) (lf 3522881) (lf 3522881))) (node (node (lf 10477894764999764770828) (lf 1008922871206674456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115288670369) (lf 918834386253217846) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 134706148212846) (lf 123710025212065) (lf 123710025212065)) (node (lf 9060024344) (lf 7305703369191469744150) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 9463472261) (lf 94564711235595) (lf 936849888300892192) (lf 9463472261)) (node (lf 55528894275589) (lf 1116978477548732444) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175202411205714526218) (lf 128657491853388) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 134155586912434) (lf 765686709349597192) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 647179) (lf 1117004865827602443) (lf 792726998811541546) (lf 647179)) (node (lf 1062944631225090188) (lf 123152013983784) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (node (lf 3440925) (lf 7674584201973245181964) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670533) (lf 900814488306286616) (lf 117108525670533) (lf 117108525670533)) (node (lf 855784546461073558) (lf 15704997940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610379350219) (lf 111062083518506) (lf 122610379350219) (lf 122610379350219)) (node (lf 3539277) (lf 7674593213570546450452) (lf 3539277) (lf 3539277))) (node (node (lf 990879889489084556) (lf 136355146301464) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 1035937877941076040) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 5903624711100845686792) (lf 195719848296484) (lf 195719848296484)) (node (lf 14629928971) (lf 127553415872534) (lf 14629928971) (lf 14629928971)))) (node (node (node (lf 1122439) (lf 9060515892) (lf 1071984265401319456) (lf 1122439)) (node (lf 1035927981061849222) (lf 12482674728) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 1117021364676395092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1949886) (lf 7453367386077380771848) (lf 1949886) (lf 1949886))) (node (node (lf 1695919) (lf 14630871140) (lf 909834889216999492) (lf 1695919)) (node (lf 12819226795) (lf 1116987273641361452) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 1103472078725873686) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3522857) (lf 101164465717260) (lf 3522857) (lf 3522857))) (node (node (lf 13745439023113) (lf 6711312408) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 1008918473160097844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 134703463465030) (lf 15101304989) (lf 15101304989)) (node (lf 3424613) (lf 936830092259754004) (lf 3424613) (lf 3424613))) (node (node (lf 14966595743) (lf 774704904525938716) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 14631256164) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 7010438362724686807048) (lf 127008828350631) (lf 127008828350631)) (node (lf 864776894657298443) (lf 738675007189975066) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548899) (lf 12483354664) (lf 7674737332057157451802) (lf 548899)) (node (lf 123708011454621) (lf 900822190525055004) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 9150593972437638709312) (lf 1646665) (lf 1646665)) (node (lf 1071986469458690218) (lf 7305631303900850290696) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155211) (lf 14631256203) (lf 7674728330355460833316) (lf 1155211)) (node (lf 129205167022243) (lf 954868679756480552) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 81372987424776) (lf 121509793800333) (lf 121509793800333)) (node (lf 3260681) (lf 666609716570521612) (lf 3260681) (lf 3260681))) (node (node (lf 11879587985) (lf 136355146301451) (lf 1044943978355015748) (lf 11879587985)) (node (lf 105564995960976) (lf 918828888695078956) (lf 105564995960976) (lf 105564995960976)) (node (lf 186922681532436) (lf 1103475378200330276) (lf 186922681532436) (lf 186922681532436)) (node (lf 3359031) (lf 6125012668180596998164) (lf 3359031) (lf 3359031))) (node (node (lf 120409073901723) (lf 918844280247222296) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 15704293428) (lf 12819292335) (lf 12819292335)) (node (lf 1826975) (lf 1103512763877933126) (lf 1826975) (lf 1826975)) (node (lf 3449251) (lf 8781370837496880168982) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 126450682626059) (lf 7305658338692754096160) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8265096193911231774748) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 9150593976835685220424) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911023) (lf 1044925282630533128) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 119860189790215) (lf 127555698212902) (lf 95118293049477)) (node (lf 1351106279510409228) (lf 1117004865827602472) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 134705744773128) (lf 7449731143) (lf 7449731143)) (node (lf 3162391) (lf 693631314334793740) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 105557411561496) (lf 14161240211) (lf 14161240211)) (node (lf 170427993604118) (lf 9150620983040286703660) (lf 170427993604118) (lf 170427993604118)) (node (lf 122059885166742) (lf 12349390886) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162439) (lf 6125057704176870785044) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305586188) (lf 1117009263874179096) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115221553312) (lf 119858982060086) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709958095008) (lf 6051162634893771505672) (lf 123709958095008) (lf 123709958095008)) (node (lf 9060122648) (lf 101165136805910) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 10000375941) (lf 100064618266676) (lf 855771896036704288) (lf 10000375941)) (node (lf 94569074278532) (lf 819749693805658152) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206375243971) (lf 9150593979034708475980) (lf 129206375243971) (lf 129206375243971)) (node (lf 25233924184) (lf 7305703361494888349704) (lf 25233924184) (lf 25233924184))) (node (node (lf 1187975) (lf 1008922873824018516) (lf 7674755355251759988778) (lf 1187975)) (node (lf 4228259887) (lf 136347495727144) (lf 4228259887) (lf 4228259887)) (node (lf 5436448841) (lf 1103472078591655956) (lf 5436448841) (lf 5436448841)) (node (lf 3211553) (lf 747674509863337996) (lf 3211553) (lf 3211553))) (node (node (lf 116558232961156) (lf 94564711235608) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 119859652853812) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 1103489672657010736) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490133) (lf 7674638249566820237332) (lf 3490133) (lf 3490133))) (node (node (lf 2214846487) (lf 918820090991149084) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021443) (lf 119860459159628) (lf 55531042021443) (lf 55531042021443)) (node (lf 196819964190790) (lf 6493920521460625080328) (lf 196819964190790) (lf 196819964190790)) (node (lf 15704580120) (lf 7010483408616565243930) (lf 15704580120) (lf 15704580120)))) (node (node (node (lf 1122313) (lf 15703900171) (lf 7674593222366639472676) (lf 1122313)) (node (lf 22542605918217) (lf 14630158376) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 126458467762276) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 2214731789) (lf 136354072559627) (lf 936857586492899398) (lf 2214731789)) (node (lf 16040583343) (lf 900822191598796844) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1103496267982045206) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260715) (lf 7305793435686459179020) (lf 3260715) (lf 3260715))) (node (node (lf 48929945346057) (lf 918834384642424856) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732417495893667069982) (lf 1117004865827602484) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265136760400524181660) (lf 1507416) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359079) (lf 127553281654804) (lf 3359079) (lf 3359079))) (node (node (lf 12819095703) (lf 864776894657495068) (lf 12819095703) (lf 12819095703)) (node (lf 954873085387358340) (lf 15704997988) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1044962122311188646) (lf 675614716802023432) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 954848892238331932) (lf 747682206444732442) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204357) (lf 109960223064104) (lf 127553684307994) (lf 1204357)) (node (lf 1008911880453079196) (lf 102265051185180) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852103) (lf 7822338331533634011208) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 1044923083607244808) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 15704998027) (lf 936838888352776228) (lf 1155085)) (node (lf 8633913990596238000266) (lf 128655745876008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 1103472077786349576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3195149) (lf 7231799293808627335180) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 85765396856856) (lf 999906875724726340) (lf 1204243)) (node (lf 12282388627) (lf 8265096202707324796972) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 12349374500) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244351) (lf 7305604288900155785236) (lf 3244351) (lf 3244351))) (node (node (lf 8043618172539944263818) (lf 109957874253848) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 918836590779400246) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 13959364688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 94561490010123) (lf 8191102054232423186464) (lf 2483101701)) (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035209) (lf 1117021363871088712) (lf 128107132035209) (lf 128107132035209)) (node (lf 24696963120) (lf 7305658325498614562824) (lf 24696963120) (lf 24696963120))) (node (node (lf 6346382602072256233604) (lf 954875276826345483) (lf 882796792335859750) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 1035944469373550632) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1103472078054785036) (lf 14966989007) (lf 14966989007)) (node (lf 3293463) (lf 828750301761896460) (lf 3293463) (lf 3293463))) (node (node (lf 46732801122323) (lf 123151745089560) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 100062269456436) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 1103496269055787046) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293511) (lf 7231862348601457147924) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 15705260056) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 9150593966940080570422) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 828739306377019400) (lf 15772475619) (lf 15772475619)) (node (lf 105562176487448) (lf 7674728322658879438870) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 13221666949) (lf 116557292929076) (lf 8191237162221244547104) (lf 13221666949)) (node (lf 1368103) (lf 918828887084204072) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1117012568583372884) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712106216) (lf 882806691161735176) (lf 16712106216) (lf 16712106216))) (node (node (lf 1302667) (lf 1035944471588290644) (lf 7305793455477668479024) (lf 1302667)) (node (lf 4228243495) (lf 102266124533804) (lf 4228243495) (lf 4228243495)) (node (lf 101553310987325458780586000) (lf 107762072190996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227941) (lf 1044928581433901068) (lf 3227941) (lf 3227941))) (node (node (lf 84022336846697872777953286) (lf 100059182432280) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 1116998268757737524) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 114361021104176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 7305793440084505690132) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 85768618180636) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1117004870257147980) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 7305577260705321746440) (lf 131407277777123) (lf 131407277777123)) (node (lf 85764591550475) (lf 7674566195271317061658) (lf 85764591550475) (lf 85764591550475)))) (node (node (node (lf 79791760533807327459983364) (lf 954863185621057590) (lf 765702102512386084) (lf 79791760533807327459983364)) (node (lf 1333088032240467976) (lf 954863182198259752) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912724082885) (lf 136355147104376) (lf 114912724082885) (lf 114912724082885)) (node (lf 3260675) (lf 909801897425715208) (lf 3260675) (lf 3260675))) (node (node (lf 3288473609) (lf 123154631262304) (lf 111063023157322) (lf 3288473609)) (node (lf 3288703017) (lf 128655344107564) (lf 3288703017) (lf 3288703017)) (node (lf 14295916739) (lf 1103490770692259866) (lf 14295916739) (lf 14295916739)) (node (lf 3457325) (lf 8191246158425383026700) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233353) (lf 128655074705432) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691405487) (lf 1035944469373550644) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321435) (lf 1103490773108179006) (lf 15101321435) (lf 15101321435)) (node (lf 3539303) (lf 828747003898052630) (lf 3539303) (lf 3539303))) (node (node (lf 35736342732825) (lf 119857236836380) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027628456416746422278) (lf 981894682815037504) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16644907238) (lf 6125012661583527231496) (lf 16644907238) (lf 16644907238)) (node (lf 85768618082315) (lf 7305676349792728727578) (lf 85768618082315) (lf 85768618082315)))))) (node (node (node (node (node (lf 155653) (lf 94567060045864) (lf 7305703371390492999706) (lf 155653)) (node (lf 87045020344130017658339344) (lf 1116978477548339228) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 954868680830386240) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407546245291) (lf 7453178234893030866952) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 109960357789828) (lf 109963646165064) (lf 792723700276658212) (lf 109960357789828)) (node (lf 102816082665643) (lf 112162668904488) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1117019159478976612) (lf 112713566560397) (lf 112713566560397)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251))) (node (node (lf 9731940489) (lf 1117015860944044043) (lf 7305793463174249873470) (lf 9731940489)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 1103478676466827296) (lf 14698569923) (lf 14698569923)) (node (lf 3244337) (lf 6051207677487115059220) (lf 3244337) (lf 3244337))) (node (node (lf 1270031589404983306) (lf 123157785346072) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953575599) (lf 15705260084) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 134703328460868) (lf 15101321375) (lf 15101321375)) (node (lf 3457393) (lf 6493974572352735019030) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597575) (lf 14630838312) (lf 7231862355198526914592) (lf 1597575)) (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 954873078876897352) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927759) (lf 828752500516749320) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000834017446539126980612) (lf 119859652853771) (lf 7305703377987562766374) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 109957874253864) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1103486371437723656) (lf 5436465227) (lf 5436465227)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 85768618082328) (lf 1044949476315889738) (lf 10403094675)) (node (lf 20669964308) (lf 119858310971436) (lf 20669964308) (lf 20669964308)) (node (lf 14967005335) (lf 134701180977188) (lf 14967005335) (lf 14967005335)) (node (lf 3440961) (lf 6125039689778361270292) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236557) (lf 1035940071326973976) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 7822338321638029361206) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738332016672) (lf 1900632) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 85770966892568) (lf 747680007421476886) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 2483200005) (lf 119858310512651) (lf 882806692772347936) (lf 2483200005)) (node (lf 55528357437477) (lf 9150593952646429409308) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044949476249747592) (lf 9150539935839179931724) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1859795) (lf 1044926382142177288) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 112159514984524) (lf 1044949473899970598) (lf 253969)) (node (lf 792728653582860428) (lf 126458467762216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 134702523580428) (lf 14966972615) (lf 14966972615)) (node (lf 3277083) (lf 720652912099065868) (lf 3277083) (lf 3277083))) (node (node (lf 46732801187861) (lf 819749693805658136) (lf 46732801187861) (lf 46732801187861)) (node (lf 855785096552530070) (lf 14631256116) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526963769369) (lf 1103478677137915946) (lf 66526963769369) (lf 66526963769369)) (node (lf 3391821) (lf 7010510426915794632724) (lf 3391821) (lf 3391821))) (node (node (lf 121506572181645) (lf 1117015860944044056) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 954873084648259656) (lf 14161600707) (lf 14161600707)) (node (lf 1053968771877191842) (lf 630578720528236552) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 116553869885451) (lf 7674755344256643710998) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 188423) (lf 14630871092) (lf 1044949473497317408) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1035922479140667432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 1117009263874310228) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16376496348) (lf 7305766411889671651336) (lf 16376496348) (lf 16376496348))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 936845485422542896) (lf 1695879)) (node (lf 12819243183) (lf 119858310578220) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 134705744871444) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326247) (lf 882806691430170636) (lf 3326247) (lf 3326247))) (node (node (lf 12282224791) (lf 116553870114840) (lf 12282224791) (lf 12282224791)) (node (lf 104466155454618) (lf 128656282812468) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853149) (lf 1103512762401538096) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 891794095985967124) (lf 3514795) (lf 3514795))) (node (node (lf 10805829787) (lf 7527046286976412385308) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 128657089052756) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108608413863) (lf 6124994647185017716744) (lf 128108608413863) (lf 128108608413863)) (node (lf 85771235524636) (lf 7305649328194964455450) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548875) (lf 3489988619) (lf 999900282681540634) (lf 548875)) (node (lf 123708011454623) (lf 8264961085922410414108) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777987) (lf 119859653148736) (lf 15503777987) (lf 15503777987)) (node (lf 131407411765419) (lf 828750301493461000) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 116560715481099) (lf 936849888569327652) (lf 221195)) (node (lf 129205167038635) (lf 12483067944) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 2007272) (lf 114912724033677) (lf 114912724033677)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 10805715081) (lf 1117019159478976523) (lf 127556100227134) (lf 10805715081)) (node (lf 105564995961004) (lf 7822338316140471222316) (lf 105564995961004) (lf 105564995961004)) (node (lf 186922882998340) (lf 1103490771094913056) (lf 186922882998340) (lf 186922882998340)) (node (lf 3473717) (lf 7305586274501646270484) (lf 3473717) (lf 3473717))) (node (node (lf 120407060603027) (lf 119859652853784) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 128657893621812) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 134703462678598) (lf 14967070927) (lf 14967070927)) (node (lf 3375481) (lf 7305631311597431685142) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335443) (lf 9060515880) (lf 738678305724858400) (lf 1335443)) (node (lf 11476967587) (lf 1053954473460334620) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 128657491820616) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943823) (lf 7453223270889304653832) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293082253) (lf 128655745875979) (lf 891813892429758502) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 1008918473160097832) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 1103496267042521096) (lf 5302214727) (lf 5302214727)) (node (lf 3178773) (lf 7305604284502109274124) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 94560953106456) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1053965469650518060) (lf 34638307581975) (lf 34638307581975)) (node (lf 14899888278) (lf 1103475378334548006) (lf 14899888278) (lf 14899888278)) (node (lf 3547567) (lf 7674566191972782178324) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635348) (lf 116554944118808) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115624272048) (lf 9150503894947532996662) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025113761) (lf 5460866824533992112136) (lf 123710025113761) (lf 123710025113761)) (node (lf 9328459800) (lf 792716003695263766) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 10000343173) (lf 1035922479140667403) (lf 101165807894560) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 9150620974244193681436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 1117012568046501964) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 828759097586614280) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 1117004867103031372) (lf 1044931881982099498) (lf 647215)) (node (lf 1062946280693858444) (lf 128657893621800) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750412361) (lf 134705744805900) (lf 53331750412361) (lf 53331750412361)) (node (lf 3473693) (lf 738667310608580620) (lf 3473693) (lf 3473693))) (node (node (lf 85771907383428) (lf 954857684640038936) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 136351925076020) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350171) (lf 134705745051690) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244369) (lf 747678907909849108) (lf 3244369) (lf 3244369))) (node (node (lf 990878240020267148) (lf 774704900767809564) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613893) (lf 128656283746376) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 6051198663690790535176) (lf 195719848296484) (lf 195719848296484)) (node (lf 123154362794008) (lf 6051252716781923729434) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 1237127) (lf 6711312395) (lf 6494001601647080685604) (lf 1237127)) (node (lf 1035927981531652230) (lf 105557411659816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 123159932862560) (lf 44535388921869) (lf 44535388921869)) (node (lf 1818814) (lf 7674728314962298044424) (lf 1818814) (lf 1818814))) (node (node (lf 7600842271574581133446) (lf 126458467762187) (lf 936856486981271620) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 7822239236948668891180) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 1103478675795738646) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162411) (lf 999900281742016524) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 126450682724376) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 112156897542196) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 134703731900490) (lf 14832804045) (lf 14832804045)) (node (lf 3457381) (lf 8191291198819703324692) (lf 3457381) (lf 3457381))) (node (node (lf 10671579287) (lf 9150359765465805717532) (lf 10671579287) (lf 10671579287)) (node (lf 954875284611965122) (lf 15705260218) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407143297191) (lf 7231799291609604079624) (lf 131407143297191) (lf 131407143297191)) (node (lf 918820090991050763) (lf 6272640667264605274138) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482576395) (lf 891797394520850458) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 918836589034569756) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 128655746170944) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458493610) (lf 7453205256490795139080) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 12483067915) (lf 882795692824231972) (lf 1269899)) (node (lf 6862972516324592599178) (lf 119859652853800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1103464381204840456) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293449) (lf 6051207673089068548108) (lf 3293449) (lf 3293449))) (node (node (lf 14027071633) (lf 136355146457208) (lf 936856480538820676) (lf 14027071633)) (node (lf 105564995944592) (lf 8486421102795223040044) (lf 105564995944592) (lf 105564995944592)) (node (lf 1531272257522401300) (lf 1103478676735262756) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3424567) (lf 6272586620770541846548) (lf 3424567) (lf 3424567))) (node (node (lf 120409073868947) (lf 954873077803057176) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 136347495727156) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1103496271471706186) (lf 1843297) (lf 1843297)) (node (lf 3473785) (lf 6125057705276382412822) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1089541) (lf 15703801867) (lf 7453232291282698944544) (lf 1089541)) (node (lf 12013854883) (lf 954848889621086236) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 128656283041864) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 6494001586253917896712) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479093893) (lf 119860190306376) (lf 855775194571587622) (lf 112710479093893)) (node (lf 97318390292645) (lf 119860995194920) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 3211543) (lf 8781343810401557757964) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 112155286634520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1117021361992040492) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332425) (lf 1103489671985922086) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211591) (lf 6272631656766815633428) (lf 3211591) (lf 3211591))) (node (node (lf 88521223397525) (lf 123159932829720) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 128657491673142) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 6124949611188743929864) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9328558104) (lf 999900282413105174) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 11074117765) (lf 12482674699) (lf 7305793446681575456800) (lf 11074117765)) (node (lf 11074289796) (lf 102266124468264) (lf 11074289796) (lf 11074289796)) (node (lf 129207314784459) (lf 9150621000632472748108) (lf 129207314784459) (lf 129207314784459)) (node (lf 3080313) (lf 7674638242969750470664) (lf 3080313) (lf 3080313))) (node (node (lf 1302673) (lf 1008922871206674443) (lf 127554758049834) (lf 1302673)) (node (lf 7449485359) (lf 1117019159478976552) (lf 7449485359) (lf 7449485359)) (node (lf 6510223437) (lf 1103473178103300116) (lf 6510223437) (lf 6510223437)) (node (lf 3244321) (lf 828755799320117260) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 1035922479140667416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644513974) (lf 1008911876090232884) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867210) (lf 1103490772168654896) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3539285) (lf 792714904183635988) (lf 3539285) (lf 3539285))) (node (node (lf 4228128799) (lf 954848888546983964) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 112162669101132) (lf 46734412161093) (lf 46734412161093)) (node (lf 196819964190758) (lf 828743704423596040) (lf 196819964190758) (lf 196819964190758)) (node (lf 15704612888) (lf 7231844337501482516506) (lf 15704612888) (lf 15704612888)))) (node (node (node (lf 40134926016521) (lf 15704612916) (lf 747687704002871332) (lf 40134926016521)) (node (lf 26940786663433) (lf 123151745187880) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920104460) (lf 15705260132) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3195139) (lf 891787498916200456) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 136354072715384) (lf 108863999901766) (lf 3288473613)) (node (lf 1450033) (lf 918836590108311596) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 134705744887830) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3309867) (lf 7453376395475658784780) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 954863182198259736) (lf 18143619751945) (lf 18143619751945)) (node (lf 1432179870104207406) (lf 119860995194932) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1826911) (lf 16443572408) (lf 1826911) (lf 1826911)) (node (lf 3408231) (lf 1071938082557329428) (lf 3408231) (lf 3408231))) (node (node (lf 14966579351) (lf 900805692213329948) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 136351925076068) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071983720075411622) (lf 1044917586049024008) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 119857237516316) (lf 6494019610548032061466) (lf 119857237516316) (lf 119857237516316))))) (node (node (node (node (lf 1335429) (lf 112159246352424) (lf 6125057710773940551712) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1116994972639232028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453641) (lf 981896882375196744) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 8781370829800298774536) (lf 15906726061) (lf 15906726061))) (node (node (lf 42333143965709) (lf 136351925198968) (lf 8191291207615796346916) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 1116998268757737512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132620) (lf 1103473177297993736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3244301) (lf 7305586270103599759372) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 819740897712504856) (lf 127556502880324) (lf 1543675923)) (node (lf 12550824099) (lf 954857685714108460) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 1103489671851704356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277119) (lf 7453178241490100633620) (lf 3277119) (lf 3277119))) (node (node (lf 8043618171440365453450) (lf 128656282812440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 954865387798429750) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287299617) (lf 134705745363024) (lf 53332287299617) (lf 53332287299617)) (node (lf 3219847) (lf 738672808166719510) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 102266124468235) (lf 7305676353091263610912) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 119857237229596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747652) (lf 8265096220299510841420) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 24696717360) (lf 7453232278088559411208) (lf 24696717360) (lf 24696717360))) (node (node (lf 7526974222789667537028) (lf 119860458741836) (lf 7674737338654227218470) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 128657088217128) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1103473177566429196) (lf 16040730831) (lf 16040730831)) (node (lf 3408153) (lf 7231844329804901122060) (lf 3408153) (lf 3408153))) (node (node (lf 29139004497941) (lf 6711214104) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 105565599039540) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 134701315194918) (lf 48933972287513) (lf 48933972287513)) (node (lf 3342663) (lf 7305649324896429572116) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230805) (lf 136354072559640) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 918839889582719040) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7231754255613330292744) (lf 15504007363) (lf 15504007363)) (node (lf 105557411430411) (lf 882787996242837526) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 13221798021) (lf 116553870114827) (lf 7674737335355692335136) (lf 13221798021)) (node (lf 56628540153895) (lf 954857684640038952) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 1008922871475208276) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712106168) (lf 891813890416492552) (lf 16712106168) (lf 16712106168))) (node (node (lf 1433739) (lf 1035944469373550603) (lf 7674728336952530599984) (lf 1433739)) (node (lf 7449468967) (lf 864785690750517292) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 1103490770289606676) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162407) (lf 7305703363693911605260) (lf 3162407) (lf 3162407))) (node (node (lf 10256524826167014998022) (lf 12482674712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911276699) (lf 918844280247222324) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 134701986283568) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408225) (lf 7453367392674450538516) (lf 3408225) (lf 3408225))) (node (node (lf 6375596059) (lf 1035913683047612444) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 119860996030548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7674512142180183867400) (lf 128108608643271) (lf 128108608643271)) (node (lf 85771235426332) (lf 720660608680460314) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 79791760605864921497911300) (lf 119858981683211) (lf 1044928583044513828) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 1008906378532012072) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130306155323595) (lf 128657893654624) (lf 130306155323595) (lf 130306155323595)) (node (lf 3293443) (lf 936823495189987336) (lf 3293443) (lf 3293443))) (node (node (lf 5435957257) (lf 1035951068658057312) (lf 114361558040656) (lf 5435957257)) (node (lf 4362477613) (lf 1116994973712973868) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 111061009776666) (lf 14295916691) (lf 14295916691)) (node (lf 3506477) (lf 909804096448970764) (lf 3506477) (lf 3506477))) (node (node (lf 10330573015638421438472) (lf 109963645616152) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691405471) (lf 128657088217140) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 1103496270666399806) (lf 15101321423) (lf 15101321423)) (node (lf 3285391) (lf 7010456384819777716246) (lf 3285391) (lf 3285391))) (node (node (lf 53328528777241) (lf 1008892084880834588) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 1053952276852965440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249672) (lf 6272586614173472079880) (lf 15638249672) (lf 15638249672)) (node (lf 1035913683047514123) (lf 7453250302382673575962) (lf 1035913683047514123) (lf 1035913683047514123)))))) (node (node (node (node (node (lf 286725) (lf 94560953106443) (lf 7453277323980437848090) (lf 286725)) (node (lf 87046200935750735069642768) (lf 7527091322972686172188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893181639) (lf 1053958873922830400) (lf 13893181639) (lf 13893181639)) (node (lf 130307900137643) (lf 6051252706886319079432) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 109960827576454) (lf 112162668904455) (lf 1044931881579446308) (lf 109960827576454)) (node (lf 129204361732267) (lf 116560715481128) (lf 129204361732267) (lf 129204361732267)) (node (lf 121509793849485) (lf 1117021365884354662) (lf 121509793849485) (lf 121509793849485)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 126450683117579) (lf 7674737351848366751806) (lf 10805715085)) (node (lf 106114751783085) (lf 7822320301741961707564) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 96767761055776) (lf 14698569875) (lf 14698569875)) (node (lf 3309873) (lf 6124994653782087483412) (lf 3309873) (lf 3309873))) (node (node (lf 102815008792731) (lf 12483067928) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575583) (lf 136354072559668) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 134705745264708) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 828750302432985110) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 14630060043) (lf 7305649331493499338784) (lf 1204363)) (node (lf 2885984291) (lf 900805694092541980) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 9150539933640156676168) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943847) (lf 7010501413119470108680) (lf 16040943847) (lf 16040943847))) (node (node (lf 86321394720901) (lf 1008911876090232843) (lf 7674638259462424887334) (lf 86321394720901)) (node (lf 26941055082509) (lf 128656282812456) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1103489669972656136) (lf 5436465223) (lf 5436465223)) (node (lf 3244303) (lf 6272586616372495335436) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 1035913683047514136) (lf 127557308186704) (lf 12013707411)) (node (lf 169328347742228) (lf 128657491591212) (lf 169328347742228) (lf 169328347742228)) (node (lf 14161600663) (lf 134705745002532) (lf 14161600663) (lf 14161600663)) (node (lf 3473729) (lf 828750302298767380) (lf 3473729) (lf 3473729))) (node (node (lf 15944730714125) (lf 1117004865827602456) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 981896881167237174) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401054597152) (lf 134706147213400) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 85763786211339) (lf 1044926383081701398) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 4630683653) (lf 1008900880973791243) (lf 891813892027105312) (lf 4630683653)) (node (lf 55528894308389) (lf 1035913683048103964) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249731208) (lf 1008926176989413452) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1859763) (lf 6494019600652427411464) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 1035940071326973963) (lf 127554489614374) (lf 253963)) (node (lf 1062946280693907620) (lf 15705260072) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 1103490769752735756) (lf 16040714439) (lf 16040714439)) (node (lf 3293467) (lf 7231862344203410636812) (lf 3293467) (lf 3293467))) (node (node (lf 83418980732527781374738436) (lf 102266124468248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 828762948696850582) (lf 123157785346100) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426767385) (lf 1103489672254357546) (lf 66526426767385) (lf 66526426767385)) (node (lf 3457357) (lf 7231871355800711905300) (lf 3457357) (lf 3457357))) (node (node (lf 720662262378037388) (lf 15704293400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 119860190724168) (lf 15235342531) (lf 15235342531)) (node (lf 23891583044) (lf 5534689829625983565832) (lf 23891583044) (lf 23891583044)) (node (lf 116557561364504) (lf 936831191771381782) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 319495) (lf 123154362794036) (lf 127554086961184) (lf 319495)) (node (lf 819750800901554310) (lf 128654403534888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1053968770869805140) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040845503) (lf 855758701897170952) (lf 16040845503) (lf 16040845503))) (node (node (lf 1433759) (lf 123159932829707) (lf 127555160703024) (lf 1433759)) (node (lf 16040468655) (lf 1008900880973856812) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 1103512760522489876) (lf 123709085556881) (lf 123709085556881)) (node (lf 3408169) (lf 909828289194442764) (lf 3408169) (lf 3408169))) (node (node (lf 819742003734659206) (lf 14630158360) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 954875276826345524) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305045) (lf 134702926594110) (lf 15101305045) (lf 15101305045)) (node (lf 3375461) (lf 8191246162823429537812) (lf 3375461) (lf 3375461))) (node (node (lf 10805829783) (lf 7822194192156302082076) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 1117009268303659092) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526599) (lf 6493929528659879837704) (lf 131407143526599) (lf 131407143526599)) (node (lf 819740897712504843) (lf 7453223280784909303834) (lf 819740897712504843) (lf 819740897712504843))))) (node (node (node (node (lf 286739) (lf 9328558120) (lf 7453340374375221149722) (lf 286739)) (node (lf 106113677893777) (lf 819740900799725596) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 1117012567241195584) (lf 15503843527) (lf 15503843527)) (node (lf 129207851638955) (lf 7010483398720960593928) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 116560715931732) (lf 127555698196516) (lf 352267)) (node (lf 102816082649251) (lf 15704997928) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 1103458883646619656) (lf 121510062301325) (lf 121510062301325)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 11879456905) (lf 1117019160754192486) (lf 7674737355146901635140) (lf 11879456905)) (node (lf 97318457409680) (lf 981896880496148524) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922882998292) (lf 134705744969760) (lf 186922882998292) (lf 186922882998292)) (node (lf 3506485) (lf 675621313871790100) (lf 3506485) (lf 3506485))) (node (node (lf 120409073885339) (lf 105559827677208) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 1117015860944044084) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 1103503967784779846) (lf 14967070879) (lf 14967070879)) (node (lf 3408249) (lf 720658409657204758) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597587) (lf 6711214091) (lf 6494001599448057430048) (lf 1597587)) (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147973) (lf 1117012567778066504) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 7674584199774221926408) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 1116998268757737483) (lf 936849888703545382) (lf 112710479126669)) (node (lf 1351106279510458380) (lf 112156897542184) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 134699301928968) (lf 6375989323) (lf 6375989323)) (node (lf 3195157) (lf 7453178237092054122508) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 3489988632) (lf 14161207443) (lf 14161207443)) (node (lf 170428463505446) (lf 9150593961442522431532) (lf 170428463505446) (lf 170428463505446)) (node (lf 14094483606) (lf 1103478676869480486) (lf 14094483606) (lf 14094483606)) (node (lf 3195205) (lf 720657310145576980) (lf 3195205) (lf 3195205))) (node (node (lf 1279039888305635340) (lf 1035944469373550616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115624272032) (lf 8265096208204882935862) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709890896033) (lf 5682227753418909384712) (lf 123709890896033) (lf 123709890896033)) (node (lf 94567060045848) (lf 891813891356016662) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 11074084997) (lf 128654403534859) (lf 127555698163744) (lf 11074084997)) (node (lf 94569074278532) (lf 1117021360918298652) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509478091) (lf 1008918473428697164) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007253) (lf 7010555456314998652936) (lf 2007253) (lf 2007253))) (node (node (lf 81605370723245044590002182) (lf 119860995612756) (lf 127555698245674) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1117015860944044072) (lf 3288719403) (lf 3288719403)) (node (lf 6510223439) (lf 1103512759985618956) (lf 6510223439) (lf 6510223439)) (node (lf 3490077) (lf 1044925282898968588) (lf 3490077) (lf 3490077))) (node (node (lf 954848892909928580) (lf 119858310512664) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 918839882200645684) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066955) (lf 134702523875376) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391829) (lf 6494019607249497178132) (lf 3391829) (lf 3391829))) (node (node (lf 990879889489035404) (lf 85765396955164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 42336097181763) (lf 1117002671233892424) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 6124985639985762959368) (lf 1892455) (lf 1892455)) (node (lf 9060515864) (lf 6125039693076896153626) (lf 9060515864) (lf 9060515864)))) (node (node (node (lf 1368199) (lf 126453166161972) (lf 828753601907441700) (lf 1368199)) (node (lf 8486322024707295297670) (lf 112155286732840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 128657894621280) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973728446) (lf 882780299661443080) (lf 15973728446) (lf 15973728446))) (node (node (lf 1187857) (lf 15705260043) (lf 107764488273988) (lf 1187857)) (node (lf 12819226791) (lf 8264961094718503436332) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 134702523662358) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195179) (lf 127555697999884) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 15703900184) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356211759) (lf 1035940071326974004) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832803997) (lf 134704134553680) (lf 14832803997) (lf 14832803997)) (node (lf 3506533) (lf 1044949472692011028) (lf 3506533) (lf 3506533))) (node (node (lf 12819095707) (lf 819740897712701468) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 136354073100408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999238) (lf 7305586267904576503816) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 954848891969896476) (lf 7231871359099246788634) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 1106053) (lf 105562176487464) (lf 909811793030365210) (lf 1106053)) (node (lf 864779649745649808) (lf 954865386053599260) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964805) (lf 1116998268758032448) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062978719843958954) (lf 7674566185375712411656) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 126456320278539) (lf 7674737337554715590692) (lf 1400971)) (node (lf 8633859947400709554314) (lf 1008911876090232872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 1103466580228128776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3326217) (lf 6272568601973985820684) (lf 3326217) (lf 3326217))) (node (node (lf 14027202705) (lf 85764591550488) (lf 8191291225207982391364) (lf 14027202705)) (node (lf 12550856883) (lf 9150503889449974857772) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 96768029491236) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522871) (lf 6493947549655459119124) (lf 3522871) (lf 3522871))) (node (node (lf 6862900449933387776138) (lf 119860189790232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084410014100092207262) (lf 1117019159478976564) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018385) (lf 134705745313866) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506553) (lf 6272631657866327261206) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 136348502523944) (lf 7674593220167616217120) (lf 872488965)) (node (lf 15235080355) (lf 8486457122796149047324) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 1117002666804543560) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449747505) (lf 828753600028393480) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552835717) (lf 119860189790219) (lf 7305793449980110340134) (lf 112711552835717)) (node (lf 97318390292621) (lf 1008922871206674472) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 81373255860236) (lf 14027448523) (lf 14027448523)) (node (lf 3227927) (lf 6051252709085342334988) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 116553870016536) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 954863182198259764) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1103490771497566246) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227975) (lf 6493992585651732906004) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397517) (lf 14630551576) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1117012566570106934) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 6272523563778688778248) (lf 123709957996704) (lf 123709957996704)) (node (lf 100064618266648) (lf 855766398478565398) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 13221601413) (lf 105557411659787) (lf 7674728328156437577760) (lf 13221601413)) (node (lf 94569074278532) (lf 864785690750451752) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 119860995326036) (lf 120410416439491) (lf 120410416439491)) (node (lf 25233924184) (lf 792708307113869320) (lf 25233924184) (lf 25233924184))) (node (node (lf 1433745) (lf 116557293060180) (lf 127555698294832) (lf 1433745)) (node (lf 3154468903) (lf 136355146301480) (lf 3154468903) (lf 3154468903)) (node (lf 6510223433) (lf 1103478675661520916) (lf 6510223433) (lf 6510223433)) (node (lf 3277089) (lf 7453250294686092181516) (lf 3277089) (lf 3277089))) (node (node (lf 116558702747780) (lf 128654403534872) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 105559827677236) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 1103492971191943216) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178841) (lf 936849887495585812) (lf 3178841) (lf 3178841))) (node (node (lf 6375612447) (lf 119857236738076) (lf 6375612447) (lf 6375612447)) (node (lf 55530505183301) (lf 1035940076964331596) (lf 55530505183301) (lf 55530505183301)) (node (lf 196819494158374) (lf 7010429355525432049672) (lf 196819494158374) (lf 196819494158374)) (node (lf 136348502523928) (lf 7305631313796454940698) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 40134926082057) (lf 136347495333899) (lf 1044926384021225508) (lf 40134926082057)) (node (lf 26940786647049) (lf 6711312424) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495237412451287052) (lf 136354072559716) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3227907) (lf 1044943974328483848) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 123154362826848) (lf 127556637884486) (lf 5435957261)) (node (lf 35737416622121) (lf 954865387127341100) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 1103472078994309146) (lf 1745107) (lf 1745107)) (node (lf 3391789) (lf 7674737324360576057356) (lf 3391789) (lf 3391789))) (node (node (lf 48930482233365) (lf 1008906378532012056) (lf 48930482233365) (lf 48930482233365)) (node (lf 1432179319744348190) (lf 1008922871206674484) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101321435) (lf 1900728) (lf 15101321435) (lf 15101321435)) (node (lf 3424615) (lf 5903651740395191353366) (lf 3424615) (lf 3424615))) (node (node (lf 14966841503) (lf 918820090991247388) (lf 14966841503) (lf 14966841503)) (node (lf 954875284611965060) (lf 128658297012326) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136904835915977) (lf 5903651732698609958920) (lf 136904835915977) (lf 136904835915977)) (node (lf 119857236639755) (lf 828755800259641370) (lf 119857236639755) (lf 119857236639755))))) (node (node (node (node (lf 1597573) (lf 116557292929064) (lf 6493992592248802672672) (lf 1597573)) (node (lf 1008911880453079184) (lf 864776897073512476) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964745) (lf 8265060189303468556360) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 6125057697579801018376) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 136351925075979) (lf 1044949473765752868) (lf 42334217805837)) (node (lf 1417261) (lf 918844280247222312) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1103475376321282056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293453) (lf 7453160222693544607756) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 102265050595352) (lf 936857580050448454) (lf 1812111379)) (node (lf 12550824083) (lf 8486457131592242069548) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 107763145932836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309887) (lf 7674539170375017906196) (lf 3309887) (lf 3309887))) (node (node (lf 8043618172539877081226) (lf 1117002666804314136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 102266796015670) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315920) (lf 15570960464) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3416479) (lf 6494001593950499291158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 864785690750451723) (lf 7305703374689027883040) (lf 1409392645)) (node (lf 1351717) (lf 1117012564825276444) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 954875277900152908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007267) (lf 7674593206973476683784) (lf 2007267) (lf 2007267))) (node (node (lf 7527046280383705464964) (lf 119860458258443) (lf 891803991590617126) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 1117009263874179112) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 93467883945996) (lf 13893198023) (lf 13893198023)) (node (lf 3490073) (lf 7305631306099873546252) (lf 3490073) (lf 3490073))) (node (node (lf 46731190542357) (lf 15703801880) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 109963645616180) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 134705745018918) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408201) (lf 7674584206371291693076) (lf 3408201) (lf 3408201))) (node (node (lf 121506572230797) (lf 123152013983768) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 119859653853248) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 7305541231908302716936) (lf 15504007331) (lf 15504007331)) (node (lf 109960223064088) (lf 7674737329858134196246) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 7231862348606289805445) (lf 116557561364532) (lf 891800693055733792) (lf 7231862348606289805445)) (node (lf 30239724199971) (lf 119858310512680) (lf 30239724199971) (lf 30239724199971)) (node (lf 8043708269824413548682) (lf 1053965472334872660) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007277) (lf 936849886690279432) (lf 2007277) (lf 2007277))) (node (node (lf 1695883) (lf 128657088634964) (lf 882802289893998640) (lf 1695883)) (node (lf 7449600047) (lf 900814488306352172) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1103496267847827476) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211559) (lf 7453277316283856453644) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856673923078) (lf 105557411659800) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105015911211163) (lf 954873077803057204) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 11811881008) (lf 15101305051) (lf 15101305051)) (node (lf 3440993) (lf 7674728321559367811092) (lf 3440993) (lf 3440993))) (node (node (lf 4228112407) (lf 128653329760284) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1008922877246570580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 666607517547266056) (lf 128108608643239) (lf 128108608643239)) (node (lf 774704900767711243) (lf 6125057707475405668378) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 79791760605869319544422404) (lf 1008906381149601846) (lf 828759099465662500) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 1035927976698888232) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1117015860944076896) (lf 114912724082829) (lf 114912724082829)) (node (lf 3318163) (lf 1044949471886704648) (lf 3318163) (lf 3318163))) (node (node (lf 3288604689) (lf 1035951066443415563) (lf 127557308973136) (lf 3288604689)) (node (lf 35737416572945) (lf 7822284272944942678060) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794259) (lf 114359544709146) (lf 1794259) (lf 1794259)) (node (lf 3522861) (lf 127552744783884) (lf 3522861) (lf 3522861))) (node (node (lf 1269787) (lf 112162668904472) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 1117009263874179124) (lf 12953575611) (lf 12953575611)) (node (lf 1843423) (lf 134705745215550) (lf 1843423) (lf 1843423)) (node (lf 3375473) (lf 7453178242589612261398) (lf 3375473) (lf 3375473))) (node (node (lf 53330676293661) (lf 85768618278940) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736542807803314182) (lf 918839883811356736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093896) (lf 6493947543058389352456) (lf 136355080093896) (lf 136355080093896)) (node (lf 128653329661963) (lf 7674611231267590848538) (lf 128653329661963) (lf 128653329661963)))))) (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 909828290133966874) (lf 548869)) (node (lf 106113677910173) (lf 7822239228152575868956) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007486189767) (lf 9150539929242110165056) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411962059) (lf 6125039683181291503624) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1138699) (lf 112162668904459) (lf 882806693040783396) (lf 1138699)) (node (lf 102815948431523) (lf 14631256104) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301381) (lf 16443064362) (lf 121510062301381) (lf 121510062301381)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 15704293387) (lf 891817185730150462) (lf 11879456909)) (node (lf 106114751766673) (lf 981894681472860204) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 134702523744288) (lf 1744981) (lf 1744981)) (node (lf 3391797) (lf 6493929535256949604372) (lf 3391797) (lf 3391797))) (node (node (lf 120407194837147) (lf 15704997912) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309487) (lf 123152013983796) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827035) (lf 1103512763743715396) (lf 1827035) (lf 1827035)) (node (lf 3539313) (lf 7010483406417541988374) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335435) (lf 123154362794024) (lf 7453223284083444187168) (lf 1335435)) (node (lf 2886000675) (lf 918820092602056732) (lf 2886000675) (lf 2886000675)) (node (lf 12101460473106039095364) (lf 1008926176720977992) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411994831) (lf 7231862342004387381256) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 95117487743109) (lf 105559827677195) (lf 792724799788285990) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 954875276826345512) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 1103490769484300296) (lf 6376005711) (lf 6376005711)) (node (lf 3260687) (lf 828747003226963980) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 128653329661976) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 1117012565899018284) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966907031) (lf 15570599972) (lf 14966907031) (lf 14966907031)) (node (lf 3506497) (lf 7231844334202947633172) (lf 3506497) (lf 3506497))) (node (node (lf 18143888187405) (lf 119860995194904) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 8265060179407863906358) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212113) (lf 134705745477726) (lf 123710025212113) (lf 123710025212113)) (node (lf 85771235328024) (lf 6494019608349008805910) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 4630814725) (lf 1008900883859898412) (lf 909828290536620064) (lf 4630814725)) (node (lf 55528894341157) (lf 128653330251804) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 119860458455116) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7305676339897124077576) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 128656551280651) (lf 7305703380186586021930) (lf 385035)) (node (lf 1062946280693907596) (lf 136354072559656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 111060070252556) (lf 16040845519) (lf 16040845519)) (node (lf 3391773) (lf 7453223273088327909388) (lf 3391773) (lf 3391773))) (node (node (lf 117108525670547) (lf 864785690750451736) (lf 117108525670547) (lf 117108525670547)) (node (lf 855785096552431766) (lf 12483067956) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12691900403601361141784) (lf 1103490771766001706) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3490125) (lf 7305658332095684329492) (lf 3490125) (lf 3490125))) (node (node (lf 990879889489084564) (lf 136347495727128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 1008916280176803912) (lf 14161633475) (lf 14161633475)) (node (lf 23891583012) (lf 5682263782215928414216) (lf 23891583012) (lf 23891583012)) (node (lf 14630838296) (lf 1044949472826228758) (lf 14630838296) (lf 14630838296)))) (node (node (node (lf 581639) (lf 123154631229492) (lf 1071944679627096096) (lf 581639)) (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 9150621005030519259220) (lf 1679437) (lf 1679437)) (node (lf 1949918) (lf 7305793433487435923464) (lf 1949918) (lf 1949918))) (node (node (lf 1695903) (lf 14630551563) (lf 891820490707484740) (lf 1695903)) (node (lf 11745452199) (lf 94564711301164) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1103469879702585366) (lf 123709085524113) (lf 123709085524113)) (node (lf 3457321) (lf 936849886958714892) (lf 3457321) (lf 3457321))) (node (node (lf 18143619768341) (lf 123151745187864) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 119860458258484) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305037) (lf 134703329247300) (lf 15101305037) (lf 15101305037)) (node (lf 3391845) (lf 7674755343157132083220) (lf 3391845) (lf 3391845))) (node (node (lf 12819112095) (lf 981879287236100124) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 123159933567072) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 828744803935240200) (lf 131407143526567) (lf 131407143526567)) (node (lf 102265050595339) (lf 7674584209669826576410) (lf 102265050595339) (lf 102265050595339))))) (node (node (node (node (lf 548883) (lf 100064618266664) (lf 7305793443383040573466) (lf 548883)) (node (lf 123705863938193) (lf 9150404801462079504412) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 1008911876358930496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690250) (lf 7231844327605877866504) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 614411) (lf 14631256075) (lf 7305766427282834440228) (lf 614411)) (node (lf 129205167055019) (lf 136351925076008) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323533) (lf 1103463281693196296) (lf 130306155323533) (lf 130306155323533)) (node (lf 3227913) (lf 7674512144379207122956) (lf 3227913) (lf 3227913))) (node (node (lf 14026940553) (lf 136355146424440) (lf 891820484265033796) (lf 14026940553)) (node (lf 864788446912544912) (lf 8265060173910305767468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 1103473179177041956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522869) (lf 6051225691885624573972) (lf 3522869) (lf 3522869))) (node (node (lf 120407194820755) (lf 1116998268757737496) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 126450683117620) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 134705745281094) (lf 1827023) (lf 1827023)) (node (lf 3424633) (lf 1044923084546768918) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597603) (lf 9328951336) (lf 7231871362397781671968) (lf 1597603)) (node (lf 15235063971) (lf 981901277468983324) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 1008916274405441608) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 738665111585325064) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552868493) (lf 954873081225707592) (lf 101166210547750) (lf 112711552868493)) (node (lf 1351104630041640972) (lf 128656551280680) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1103503963624030216) (lf 6375989319) (lf 6375989319)) (node (lf 3227925) (lf 7674539165976971395084) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 12482576408) (lf 12013756563) (lf 12013756563)) (node (lf 170428463505430) (lf 1116987273641754668) (lf 170428463505430) (lf 170428463505430)) (node (lf 14899789974) (lf 96768163708966) (lf 14899789974) (lf 14899789974)) (node (lf 3227973) (lf 8191075026037589147668) (lf 3227973) (lf 3227973))) (node (node (lf 1279038238836817932) (lf 128657088217112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624206496) (lf 954863183272247350) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709958095056) (lf 5903588682303826657288) (lf 123709958095056) (lf 123709958095056)) (node (lf 94560952975371) (lf 936849887629803542) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 13221568645) (lf 1116987273641295883) (lf 7305766425083811184672) (lf 13221568645)) (node (lf 11544076450) (lf 94561490010152) (lf 11544076450) (lf 11544076450)) (node (lf 120410282221763) (lf 1053965471798001740) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 7231916385199915925512) (lf 2039929) (lf 2039929))) (node (node (lf 1187979) (lf 119860995194891) (lf 7674737340853250474026) (lf 1187979)) (node (lf 3288719399) (lf 15704293416) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 87970862596116) (lf 53331750395977) (lf 53331750395977)) (node (lf 3522845) (lf 7305658327697637818380) (lf 3522845) (lf 3522845))) (node (node (lf 116558702747794) (lf 1008900880973791256) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 954868679756480564) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 1103486374122078256) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473749) (lf 7231916391796985692180) (lf 3473749) (lf 3473749))) (node (node (lf 2214846491) (lf 864776894657396764) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 954875283671515212) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 6272559592575707807752) (lf 61029808136231) (lf 61029808136231)) (node (lf 126452897726488) (lf 6272613645666841002010) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1630343) (lf 15704580148) (lf 7305658340891777351716) (lf 1630343)) (node (lf 26940786663461) (lf 116553870114856) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1117015867520909408) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973728446) (lf 1044942874816839688) (lf 15973728446) (lf 15973728446))) (node (node (lf 1140957193) (lf 136354072682616) (lf 127556503666756) (lf 1140957193)) (node (lf 16040452263) (lf 819749696892747820) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1103490770423824406) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244331) (lf 7453340366678639755276) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233367) (lf 136347495333912) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211743) (lf 128656551280692) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832738461) (lf 16443179096) (lf 14832738461) (lf 14832738461)) (node (lf 3539301) (lf 999880487445659668) (lf 3539301) (lf 3539301))) (node (node (lf 14966579355) (lf 102265050791964) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 123157785378912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 7674521149379438624776) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 954848888546885643) (lf 7453232287984164061210) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 1138821) (lf 105557411561483) (lf 8191264180520473935898) (lf 1138821)) (node (lf 1008894837821505680) (lf 119859250954268) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 40136939708425) (lf 9150620994035402981440) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 720650713075810312) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 15704997899) (lf 891802892078989348) (lf 1663115)) (node (lf 8633913991695816810634) (lf 105559827677224) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8117504253868195217548) (lf 1103469878763061256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3178765) (lf 6493929530858903093260) (lf 3178765) (lf 3178765))) (node (node (lf 7674638256168252833928) (lf 774704900767711256) (lf 1044949475913236548) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 981901278542725164) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 134702523777060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162431) (lf 7231817312605183361044) (lf 3162431) (lf 3162431))) (node (node (lf 8043492070650799079562) (lf 1008916274136809496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 136355146301492) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 1103512764146368586) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539321) (lf 6493992586751244533782) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 136347495235595) (lf 747685504979615776) (lf 1409359877)) (node (lf 12013887651) (lf 1053958871506911260) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 9150620998433449492552) (lf 128106595131529) (lf 128106595131529)) (node (lf 24696963152) (lf 7231871349203642138632) (lf 24696963152) (lf 24696963152))) (node (node (lf 112711552966797) (lf 1008916276754251848) (lf 7674728331454972461094) (lf 112711552966797)) (node (lf 95119232770189) (lf 116554944118824) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 84671790792716) (lf 14027448519) (lf 14027448519)) (node (lf 3277079) (lf 6125039685380314759180) (lf 3277079) (lf 3277079))) (node (node (lf 29139004465171) (lf 14630060056) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957911) (lf 1008906378532012084) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1103492970520854566) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260743) (lf 7010501419716539875348) (lf 3260743) (lf 3260743))) (node (node (lf 121506840682651) (lf 126458467762200) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 1008906378800791606) (lf 5033746499) (lf 5033746499)) (node (lf 123709823778976) (lf 6493884492663606050824) (lf 123709823778976) (lf 123709823778976)) (node (lf 12483354648) (lf 7453367393773962166294) (lf 12483354648) (lf 12483354648)))) (node (node (node (lf 11074183301) (lf 112155286732811) (lf 882793493800976416) (lf 11074183301)) (node (lf 11544076420) (lf 900814488306286632) (lf 11544076420) (lf 11544076420)) (node (lf 129206509461699) (lf 128657491918932) (lf 129206509461699) (lf 129206509461699)) (node (lf 25233924184) (lf 1044931879700398088) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695889) (lf 116554944118795) (lf 7305766433879904206896) (lf 1695889)) (node (lf 4228243499) (lf 819749693805723692) (lf 4228243499) (lf 4228243499)) (node (lf 6510223377) (lf 134702523645972) (lf 6510223377) (lf 6510223377)) (node (lf 3195173) (lf 765688908372852748) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 1116987273641295896) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 128655745876020) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253801626) (lf 1103496269726875696) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277145) (lf 101165002588180) (lf 3277145) (lf 3277145))) (node (node (lf 2080595991) (lf 1008892084880736284) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 128656552181836) (lf 55531042054213) (lf 55531042054213)) (node (lf 1612349146650951718) (lf 7231790284410349322248) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 136348770959384) (lf 7453205266386399789082) (lf 136348770959384) (lf 136348770959384)))) (node (node (node (lf 79790579942186610048679940) (lf 136348770959412) (lf 7305676355290286866468) (lf 79790579942186610048679940)) (node (lf 1333091880732508196) (lf 136347495333928) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1495239061920055308) (lf 1117019166055792742) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3252619) (lf 7674755336560062316552) (lf 3252619) (lf 3252619))) (node (node (lf 2214731785) (lf 123152013983755) (lf 936859785516154954) (lf 2214731785)) (node (lf 35737416605737) (lf 102266124927020) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 93468823470106) (lf 14698586323) (lf 14698586323)) (node (lf 3440941) (lf 891789697939456012) (lf 3440941) (lf 3440941))) (node (node (lf 48929945329673) (lf 100062269456408) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691405495) (lf 116554944118836) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025195727) (lf 134706147819630) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457383) (lf 6272586621870053474326) (lf 3457383) (lf 3457383))) (node (node (lf 1318945) (lf 954848888547082268) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1117019163908309094) (lf 1630279) (lf 1630279)) (node (lf 136355080093896) (lf 6051225685288554807304) (lf 136355080093896) (lf 136355080093896)) (node (lf 85770967482396) (lf 7231889373497756303386) (lf 85770967482396) (lf 85770967482396))))) (node (node (node (node (lf 1204359) (lf 116553870016523) (lf 828752502127362080) (lf 1204359)) (node (lf 1008911880453062800) (lf 9150449837458353291292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852101) (lf 9150503904843137646664) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307833036972) (lf 6272631650169745866760) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 80999653353768227677749252) (lf 954868679756480523) (lf 127554355396644) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 954873077803057192) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 1103478674856214536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3326221) (lf 7674521151578461880332) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 900805692213133336) (lf 1044949476047454278) (lf 1812127763)) (node (lf 837769598262853778) (lf 1053958872580653100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653250196) (lf 1103490771363348516) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 693635712381304852) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 1008918473160097816) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 9150449851752004452406) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315872) (lf 1103512764549021776) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 918828887084204043) (lf 792721501253402656) (lf 2483134469)) (node (lf 55528894275619) (lf 1008892085149630492) (lf 55528894275619) (lf 55528894275619)) (node (lf 8560226109437932765320) (lf 8486457149184428113996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007251) (lf 747672310840082440) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980976582794) (lf 112159246549068) (lf 909818390100131878) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 123159932829736) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1103478675124649996) (lf 14966972619) (lf 14966972619)) (node (lf 3195163) (lf 7453205258689818394636) (lf 3195163) (lf 3195163))) (node (node (lf 29138736029701) (lf 136347495235608) (lf 29138736029701) (lf 29138736029701)) (node (lf 105015642841239) (lf 112162668904500) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 15570616358) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244363) (lf 738671708655091732) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 1035951066443415576) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 105565599334464) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 7453115184498247565320) (lf 15772442819) (lf 15772442819)) (node (lf 112159246352408) (lf 891795195497594902) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 1105927) (lf 14630838324) (lf 7674755349754201849888) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1008900880973791272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 9150593983432754987092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007261) (lf 101164197281800) (lf 2007261) (lf 2007261))) (node (node (lf 1302663) (lf 128657088217099) (lf 7674737344151785357360) (lf 1302663)) (node (lf 11879702699) (lf 918828887084269612) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 114359142055956) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227943) (lf 792710506137124876) (lf 3227943) (lf 3227943))) (node (node (lf 10256632915856606773254) (lf 109955995041816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816351084699) (lf 119860189790260) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 134705745100848) (lf 14832853205) (lf 14832853205)) (node (lf 3473761) (lf 882786896731209748) (lf 3473761) (lf 3473761))) (node (node (lf 6375596055) (lf 1116978477548240924) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853827) (lf 116560715612244) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777095) (lf 5903633718300100444168) (lf 131407277777095) (lf 131407277777095)) (node (lf 85770967089180) (lf 6493992588950267789338) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 79174032212100) (lf 100064618643510) (lf 7010555471708161441828) (lf 79174032212100)) (node (lf 10994466657705893576714) (lf 105565599039528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 9150621011627589025888) (lf 121509793849541) (lf 121509793849541)) (node (lf 3326211) (lf 999873890375893000) (lf 3326211) (lf 3326211))) (node (node (lf 5436088337) (lf 128657893621771) (lf 15570763864) (lf 5436088337)) (node (lf 4362477609) (lf 981890283426283564) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 134705744920602) (lf 1728707) (lf 1728707)) (node (lf 3178801) (lf 5682272796012252938260) (lf 3178801) (lf 3178801))) (node (node (lf 10404098780955983101962) (lf 116560715481112) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372703) (lf 123159932829748) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 1103490773510832196) (lf 15101321375) (lf 15101321375)) (node (lf 3408241) (lf 6051252714582900473878) (lf 3408241) (lf 3408241))) (node (node (lf 53330676293657) (lf 1035913683047710748) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106405347334) (lf 9150503900445091135552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644907208) (lf 7231817306008113594376) (lf 16644907208) (lf 16644907208)) (node (lf 1116978478555529244) (lf 8191120065332397817882) (lf 1116978478555529244) (lf 1116978478555529244)))))))
set_option maxRecDepth 524288 in
private def p29692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5a89cc09522710a6604a82988cb3192c32c45198c9a146289ec0952279103e037840e82cb01ac0b2408580d2021205dc091017502e604880b8817f024405f451f8c9a147a28dc64d0a35145e32685168a3b193428e408180d20202898c0932261065e0498196832b024c0ca419b8126066a8aac04d22a909b6036826ca48305e4102523f80d607940b2523d83ca46ee03591baa47716fc018520d891613b237cc7850df1472e07c91caa3cb123c8a747598c3a0b12378c2d101fa0e64181428180d607948f2417f811a0764140817e8d8748341ba428185021bc43614741822613b238ec7590e391b7e1ba86df0f121c6238fc71f0e8145f6026917c80ff012c03f46e1811203cc152803f013d19ee009867b0dc148e608d816702b148de0838310a46b048c0185233848a44da918c06d03ca0cf40b2522f8452094a916c4090a5944ee04a913a8d4f01a40268080819b1a9c0665163809a458a915c115245312e407546818d02028a8f2c16500324792913c2e5062148962628530a4471cc4345467d80c2023c33e92168f0f1e1c3958729074146ce16a91b28e6b025416f80ea88c3025c23046a58222085a350c0cd0d421a943cc87890d161cd403c800707f14886083922088cb025c232522180da0b84075467783b2022c33b521f81ae03a4186400d8656003233bc11f065619da90ad21508c9487601a80a2a437035c18852198d1e1bba90bc4a300c20edc20d83faa427484c0665215804603aa909c6a50d1e01ea0adc06102da056a908c0d301ca0c328f9c16d23e5483e35080cca41b483406651d180c209c401c8076a37305b407b8273059e003603091d10eb21b8412f800d000a46e28e8c0610d261ae48e8520d8d4e1c6e3bd871aa417034c0728310a4130a7418446c18d6a1b028e0c013019a470433946f38eb21bca901c1d90116480a397c7890e5d481e11582c6a40b04848f0473b8e3e1cea901c37102fe1b1638e87590d891a0634080cc856f014c15b822b04991a8e35180cca40347b41d051ff820e0c228fec3a3069147ee347869a8f0701b43c1427f811a09fa8fcc1ed069147de09181cca3eb0bdc1d051f380c203dc0e8820302b21ad436946f18ef61bc28f8c111062147be37987590d391bb6048810705761bb28f6c78f0e45249e493813b028228da493c9af0286249a33dc7590cf547ae17082648dcf1c2c3c286e68f070b843c151e985fe0e6a3c7c7910f1d1d363ce874ca3cf08441d751b1820a46c28f2c10b00fd478e25d80eaa3c301ac0f8833b02c91bae3cc86eaa3bf1e2436f51dd8da61a3e3c4868ea397019413991caa3b7018c0ad467780c619da8e9c3212347468c32951cb806e01da34cc79b0d311bb602980b88db71e6c37646a980ca474a340c6a10f321a5a33ec73b019a1a0435446718db61b84338867d0d161ce48e551d98d4a03328e5d1cb00f5475e06683fb0d4a47563c48734a3a7089c13051d180ee000c0ac4701813e0c0c34c879b0e01473e8e780cca39b473406646b58f121ad28e7c6b50f121a928e6c6a70d6e056233bc0cd0d4a19dc35a815e8e0b19f438251cb800e0fea8d8c091037e46c2358c7990d614726176806d067209928e3c77b0d8547161cb8202a36f46dc36d51c38f321b6a35fc79b0d7d1cc63cc8730a3831e6c3514199812606628dfc0d3061146f606686a50cee1ad40ad51bb824205928dcc15900ee1ac48dbc7990d151ab63cd86ac84af025412b5167812e459a8dac67d0dc1095e1748296849f093c00d8256833b024c0ce51b3844e097a0cec12903391bfe18180cd0dfe1e6435051b180a202e23c1c22904c9020e03480828d0b1a143c151af821a0c328d6c09303391c5632683e30ad6145a344c6890e29196e326865aa35708cc11a8648a31715bc8c551a98c9617d432c51a783f6167a8d2c0ad093d468e3c687078f3a1c1a341c78f0d061c8c1cd51a185e60e6a8cfc64b0696196a8cec22d0061466e0ff839c8e231e7c388470983fa0e7235ec709073a1a0c39146878d0e1af28ccc05704a1465e10885b6a32b0d8c1b2831b0529464e8c78648a3231e44384518f805600b42e1518d84720bac14a518b841a02b40e451898c7a44fa8c3c2e9052546161738294892b18642b0845309291d76328859d09e71e3c3c8875c89d313a406b84f2a307006401683eca3030d8c1b3809504560ba414a517f86fa0d8a8bec069021a01fa8bdc125029545461e09150a2f3025c25e83c108c945de090814aa2eb052c01582528e2f1e6438b517381ae039c10b5171883239d28b7c7370d6f1dec35b516d881e45ae2ed8648a2d303740718030845b08b41178648a2cf12fc23251658c8614aa8b1c10b22c301a403f421f8ace127a10cc21f01a608628afc61d0cc54576325865aa2b716ac8acc4b909e1455e18880e504354556034810d0101454e08883a90621454604b84bd08b9453e2d68662a29b169c331514b83d2085c2d48662a28f025c1dd9146a29312dc037842b0772103a8a3c479096a11728a2c5430ca9450e30e91418c7e44fe2b78662a27b180c89dc2eb052d44e61188292a26f194c89ac5c70f1a1d9e3ce8766a26718fc30e85670cc5137e26f84e701d544c60988196a25f13e427d8030a25b0bec31d426d84620b9c136512b85f60aa2894c25b04ed449e26884d518a1) (ReplayFast.packedGroup 6 0x4d6604a82e901d54d5e30c8610a6ab0bb41325353891e13ba9a8c57d0a554d3e2d481c104354d3609791aca37b018c8de534b844e09fa9a4c05b04a5089611282a304fd4d1e2dd8648a68b0c1c30e80af058d473e1668225053e09fa1fac4bd07e905760e891cf02b90c4e1ae918686170c4c06a830aa6874644391534186ee0c541b0533f8ade02dc0e6533d876249fc2db533b8eae1d9299cc7670b8d4cde2b2851682ab048c0ca414f82aa00640a7533589ee1c52999c4f70a2d4cc608484ee87eb0f0420743eb87d600741fa532f8d0a18ea996c10901794cae2af932989ee1462993c7670b894c961ec8474a64713dc28e53218112023446d531f831a072a98ec4f50a354c6e27a8518a6330a2c1b3530da61a143298bc21107594c562b084530aa54c3e2b1930ea6271d6c2ce53118796145a987c18d0aa94c363a887950ca14c2e3c68650a6131d6c3a6850ca60f0f2c2e2530582921472981c5350a1a142c09a83cb039a127c0fb84c90b494c0627b85529217063447ec4fd0aa923ae8f6839c8413083c10480ea91b70bec156489585e218ca3c7c78f11fa225447592bf0f1e23f42bc88db0cce1804305890aa5ff050c0d752fd83ee06b297dc4c90b5d321e3a486fd055d242e0468c870cc5236e33384c1118b18cc454c2f10cd522562ae88ea90630dac1ce47fb851618423c7c831118a23ac97d88a9112a198c31f864d0c96236c48585350f1e4bd43fd818d0b0e15523c7c6c90f1e194297dc89511d64be61be89098b0e19aa482c28b06c1231646289050ff5231648488a925ea1b2c3a288c511d52426045808f112a0df433588eb0a96152467d49058ac623aa462c84b0ac22312418c83110964be4462484b811e022497b4831920a1d2437e8089011a242430d883110954be630c890890630abc1218830a5ef134c23952f581160224979c1fd03594bc6045808f011206a423992ef8e8a1b2a976c091020a03aa975c56f231603ac04881c8a5d315842ac46d184061b4404f52e780aa02ea972c05704a54b8e34c8732a5c30fec96fd22300f548a60f4811324514b763588696a5b7069c04f52d98b72183a96bc56903994b5601d841707f64b4e9118078a5a34b44870842321b14b4620b841d21b94b3e02480baa59b0b9425d8632a5971614964c4fd0aa54b1e0f5812903294b162a79130a5870b8c18652c183d605920acc1dd0656056295fc4fd0aba15d42a952bd8246078c0d98194a57703d4020846f01454ae60ca81990262154a95bc03900f548ee2e0923aa56b179432452b38b861922958c56d0cc54abe2be85aea55b0cdc1e1c3c507861922955c73b07f14aa617183a325394a9e25b840ea54b0544951c56d03914a8627a8516a53f088c8e891b704bd4a7608a8310a53710b4207529980d607c4075529785ca19a294ac57d0cd54a4e15d824ea52307cc0b2528f8c321852946c10d22d94a2e1728308a5130b94186528783ea0e52942c56b0cc54a0e0ec8180a5030dec075527f85c607d4915527d89ea1c5293dc3b307f11b4634c86d0a4f3483c1f85277867e192293ad1dd040947be01a80ef23dd49ce0ba8efaa4e315ac28c526f8d161ac492b526d86421c1c390839aa4d708b4129479d820a1e72927d24f0d1549a601783eea2eb45d4355424d80420932933c1771df5486690c827ea4cb08b412a5263898a0ee42075261809a45828abd1570ddd497e1ca82f10ccd49761d983faa4b7186c162525983e246ea92bc1d7023e476a92ac3b9085a0fc2929c6190cc5471601582548dab00dc0e780790d221b548e2834ca4a3049c324524f8d62056a926c3b907e1492e30d82c6a3df027c8f7827ea4931a6c91cc6b523b548760898216a41f0efc1de8648a3cb014c1608493017946e62be8666a2eb1ac48ed5171821645b602591608e0303cc01f82a50e01455e8ef91b28f3f0a74378479d89e24794276415f823e057a380c0890e011a0604486808f3701bc8b6467d895619f2338c0670ce105fe16b817e8cef0b6433b479980ae45d23c8c11122ad1e260e8923882b707440ad478583a246e23bdc08924391dde212917080f7018403d407780c201da03ec06100f901e6030807884bf019412f40a38112028a0c0c08b0301060e045818287fb019c1fe43fb80ce0fea04fc089013d0fe603383f887ff019c1ff426380ca098a130c06504c1057e031815e82bb018c0ae415980c60562224c08f0891028604480a08eeb134c238407f80d601fa3b4c7910ee91c4e3c887128ec71e443b447438f3a1d0a37ac79d0de91b1e3ce86c68ceb1e2433a46d98f121b62357c7890d5d1cae3cc920e8e531cac394470f8e561c3a37ec72b0df91ba639586e88d9f1cac36747618ec61d823a8c7630ea11d1e3b187468d9b1d8c36647718f0a1dda3a2c7850e891dae3c2876a8eaf1e7c3b8472d8ef61d5a36ac77b0da919ce3cd86728daf1e6c396467f8f361b5a009c67f002519e633c80128ceb19d400946738ce6004a923c1d905ae0dc28d9c0652365491602b814aa487040c0249160a3d701b48f5518d812a46328c2c0952309461e04a9186a2f7015c8bd515b8226456a22ec09708b902f604880bc84cb01b4132445f812e117a231c09708c509a6036826884cf01b4133426b80da09aa14dc09505350a4e04a8292852b025414a4297812a)) (q (ReplayFast.packedGroup 6 0x9c44138809102a168c7c6875b02d251563838322a8a70dac1a4545180d601a4a25cf9b1c5e05b4815486981be034410e9447002a008412980e100d601a400f8869289623640a88311289a513e6e5816b1bc1513613981771e6921a646c8868a8970384068806b00d2007c00a827104de23640a88311289337940b58dd0a88f005400f94452886508aa22c06d00d601a471f8fa302da40da401c06d00d601a400f8015100650fc71f8fa3288205a47a5944391b20542a20c7b10f5201b400a802104a61f341229072a87f01bc035801f002a14b446c84fd02a21f1ca11c06d00d601a4a118de302ee3c12a11c06d00d205c40b58dcc91f701b403580691c3a05c47c948038cb245741a5880310f321e446cc06f00d622de27a852c90f321e42fa88af0f961f0429987bc915f22bc29d8537116d22be4688541115d21e63da886911f614dc46c825b10f123ee43e825b11f521a641385371039200e8ae8069100639ec03580691be20d2c07180e101a201bc00f80150a5a196427a81511bba1fb443487b502ce385c1d286690c6613bc30c914090d3038c068943e900745741a5806f00d6007c00a88031f8a14b432c84f502a23da40b487b50bea508a401d15d10060d2c07180d100de01ac00f80150a5a196427a81511e1a21a43da943f8bea13c2434c06b02e63e341d4936904e620240a0881c9007038c06884f10cb20d2c07180df01a201bc035801f002a00842fa87b504a613bc0b4816d0a5a49f40a88f2d1e7e085c43482712286200aa1ec27121051f3e36b83da8f6b1ea43e787b4a877397c0b78de6a86f3c94a1b8dd300d601a4a1cc1671bcd50de0358f2500d2382a792cf2502da05cc7844f259e4a05a47c24815904e07fc40a5435872e50ba72bc26f1cad50ce2b1818d038d1f3e12d87cea863198c2b6856f07d950be07080d106214fde1be83ae8fdb1fb49fb542d8ac6198aa15c06d00d60e2c18a8348a85301d4705542784e609c483e542584e61ea2a11c7bd0f961f3498987c0a11301bc0348e5b04e24222a10c0150042094a989d3e126251cfe07180d109e10d1e036806b07020d1a003c6910e6e106c1fc800700f119c633882608e5f190c323823a8e3f04bc09281c68d3f158c0e644ad876610541fc444984460b6c13043dd81de12b41da846d08921cfc38f868f0e5e1a7c03d83dd0486028aa0fc151029650162b6851681970fec065826080930124a02541d894611a422483db0e5e1cfaa0dd169081d5066262840ea82f16e430b54158906504e1dd845ca823153c8d6540fa35609920afc1d702bd503627f83c90c91502e00d814aa813034406783bb00b200c2131c2d504c5501e0dc81548897158422592caa80b040c040540391d6195aa00c5af26ca137a9ffc21309ca16ca9fec1c925ae4fee09191aca6a3130430383c908bd0cfe2be91b9252a3a0c9d193510b5e48f419f84f50c9a14a428b92b522914fe69fc93fb1246050451953fb8276050c4d553f992d227f409e8b76a7ef1e8c3e081430f611fb69fb87df02821fb29fbc13d02762162434d3f71056090443453f7848e090c40453f580da099c01380eaa7e74c9c3c653f189ea19229f7c04b01051d4e2fd86588a1f0f5c287875327db1c3c19253eb8ad216ca9f4c3810cd54f9e27e855307ea14c29f2d3e50ed6171a9f2c70b06494f8e0f39358a7c30f5c99353df8cc207240e3805101794f76229849ca7b71d1c3b653d9a3220c8a9ebc61d016e0b1a9eac24305ee0ac29e9c7630f014f462b985a0a79f0dac3344fb98486172a74fc0970126158c2ab4e999f723a7c2348e989f7311ac2368fb8a6a313d49a853cd89c216da9e0c097012200a400b861927814f2e1ec85c4a7931d4428553c78122009400b809302a2072a9e2c56f09351fc62ae87f0a7870dac94a53c1893a126c27083f0a77f0c8c38793bd8f2e19429ddc091012a4e9c16153b98ed61c2a9dbc13b06451f8e04880930fc54ed612091d29d07159498d485d9e42068c74147f1812e024c2bc85568fc715a410881c88f8b025c049855f27611e9e3d387e30f66050c3e247e3827a04ec42e47a78f4e1f8c0a087f0a7670c8c3878752a54b0244012801701264a940e253b189ee15629d7c311058517662ec8648a75b024400b8095004e094c16453ab8ed617129d4c2c701b6033c18853a7802e009c12953a58f1a194a9cbc09701264e5a9d1c57d0b614e8604b8093273f13f42ac539d806a01e48fd877a9d5f069c0d08eaea737036c067830ca26b44d432851a3a3460c8a761c1a51d854e6604b809311224e5e27e85870ab54e56173823104cd4e4e170938aa7232adc55383d5153d4e3e261879aa71b08dc11c8648a71708a413343bd877a13d41f95389822a13ba94dc3b925354e1e08883a906114e1622f84652707158447e5381811e12b43955059a70216542cd9058a70344642cc9056a6ff07b41ae8194a6fb04449bdc1e701d54de6088937783d203aa9bac2df06194dce0f382e3074e0e529b2c06b26c949e602d9278a6e34d64075809306cd3a2623584691d114dbe9b38354a6db18e43428792a5a74b4c1fc536b8c2e186422e536982d205dc7d55367869a45729b2c06f0a5d4d8e2628666a5bf129420d92df07fd4d8623580a0a6bf015c0a8418183ae047c0c0535d85c60e529add1fb013d) (ReplayFast.packedGroup 6 0x4d43e086ab8ada4c6a0e0c1c10cc5030e034806f00d637b408d80c31c02075c8ba948e818700f4034806f00d637b408d806d1c72038406f801f032e46b40cf81450d561abc358869b02b2476c73180c303a20d7404f8e111c8e0a7415093871ca1238e037806b265614bc2b985750f722346468853f11c5523e01e81a50289517e01180150aca517aa46c56b0a3d522e07180d1091e13b293ac16d24ea01daa44c2a50145521e111825ea90b0e8ca174e59883a105472c482b9056520e2b99364a903106c7b4545780de515ca3fd47f083a43ee20d90faa8ff43cca3ec42521e151d6034947328ea106473e547ba222108c8905479882e107488d54779b1210846bf5473883a51caa3ac0691d0151ce20d91249fe33fc40d18ed0a8e3091ca37c32727734ee42e5546da20e360a354c2d50d5151ae07180d109d93d6607180d11eb141be138929e9d9f518c07c806f00da41bc7678039054a1dec8fd8076a8c70bcc1399464a8bf159c1f6545780de01a472d8e5f08323972a28ce75082a39baa23c4f5266d20ae41594438afa4d92a1fc6250cd1441e01180150c9a0fc27acc48909d939de07080d10619370673b846d1b8120d60c6831506c520ae46c882b106a1ee4480841101c6034403488d10a7250fc7ac8e6d0826441a7acc8350f722404468853907963d6432b543f906a1ee448088d10a7220ac2088803082e106c20880e301a213c4889543d8ad64a82415c835105650f446c84c90f72240403780690042234429c943f286d50f641a882b01c6034420884f100de01b40348021217650f4738544186564412a1fce73287b4b94a219096a86f01bc03690bd28c642ea84bd097084a4252785d11f084a4482415d43700de3c2c7b088d910563d9620888029eb31e343a685129e1701a403794371bb23d9420890e71ec6108c7ac806900de37640358f0b1ec605c42d58f2900460054741857507da51042458f19038a50f47455437a86e20d4208943f0e7e106ca2394211e79511e0368f49288709c4413543f882250dc20b841d287d510607180df01a2007c0cb920d25ad50fe74188031ebd50f60d187a2a86f01a4a1b87b91bba1054a1e8dd6a86f20d40349437082a375ca1e87cb0a8a2402a1ec4111d06200aa1bc0691bb9002639b91d50d6e476400491da906b164c41a510789e239ea41ac8350822038c06884f1220d395e321852c9c87395c721510789aa1ee4034943d1cf520d626a9437083a1d74a1b841d220e135420887b901c60344036802109e24304972909904e220d2a1bc4d508221ee4a1b943d8a7e14cc46c88e2a86f038c068806f09e24472883c4d50822038c068910709e23db2971c707064d4b862b5931aa20f10443dc85fea1cf104439f4fd5a1ce3f540d28ebca1cf069c0d08eaa9beb01bc0358f8b02d23ca26d6c35b063d36ae229860e82bb0cac16c815c9a5f187405b849e91ab037c00f913f032d22fe3c6887f8e0e0c8243ec8591b9236ac434c1a31b8d216642c8daf034a37d242cc1a7034236b2008c4d510f90016008800525c120ae037882b10a3106c2108f58905701bc034881d9bb2104c6eb481980d601a4a1b480f883610848734809a5c60282401c023002a0fc23dcc659101e1ee440187bc8f731ee48cf88590bea200c3da94409007200c3dc885110b201b400a802122ba094c404944520e60ea413a90a6901309c413994510752420a401c80f10b2200c264806f00d2209c3d48819087a0f2c415880909a6206c2e283e30eda20743a888158282144a3dcc85110b2205407080d1002a008443487b90622094ca2082ff287921a606f80d1043a0054010944504e2094ca28481581be034410e806b003e00543d488151f1a05a4434485190b2038406f80d100da01a400a80211c7e4574428821d1c2e0c4472a82531c5e09bc40a87a890a301a400f801510a21ea440488d902a220740a08ddc90a3467c03680691c7e01ac6f880150042094c717826f1caa0e8c732832b10a2091443f480f80d22164401806f0822457446a880f1ce6104c7368023002a34ba407d19f00de01b4035841b117e3efc85e83a510f2441c03a832b101d235606f80d1043a22fc43c80df01a208740348e1700d637c400f801502ce510c6ee48bf90f201bc035841b1f7e05b482e487989aa1f2a434d4431e592166037806b10b2517c297485990b2467c32c8879287d216640180df01a201b400a8021043a21a442c88bf048a094ca2b901b288e166c3e548598f62219429b88d910b122fe264806f00d210f447a84d3117e0f8c46a85370f99515e12280d101c20c4468a80df01a201ac03482731bc20874702816f28ad51a617f83a0916701bc035852d09fa22ca96ac3b325a9519e348872d0a8d5196037806d00d238e483782752145518e037806d00d210642128e38a14b01bc035852ca0e301b40348e3d20e209d48525461848a516aa2fc5871045517613782711ca9516e2e39459a7720c82697c8d907e122be2b5915e90d3516446c88ae9007200c06880e110d21ee43d4945706221f3417f863b0efe1d9c2e3827100da34baa2cc7cb0f7a236429987c0a8af1ea43dc80e101a201a400a80210f620c4412987cd05fe091471048699006037c068821d01c201a400a802104a6511c434945128ae39ec70b881504de4a7472a545780d6))) (q (q (ReplayFast.packedGroup 6 0x3ec2039d45700d201cc006825d1cb2397a12ec41101c60344278825d08ce20ac03480730822030c6dc803d00d6379c08d848d1c16074492488e284bb20ac09a841101c6034401180150d5d030e07180d1241901ce06180730f51030e006841b00da030c12e90ad23a25084845425d801a105c20e90ed082209367ac910701c6034427684870cc5030ea2b80c309221a2c358868d105600dc006841d026a1044036806b00be1e8412e904b1f6242bc0ac878903a2046c87c84ab076e093212ec82b00d61a2c358800d083641247d781d10236476a126c67304ba1caa061c00d082e10748764077a3da195a006c0c300de01dc006841128fe0516246873e80ef0034061882b026a104407180d100de01ac0118015040a093403b936921c2109486f86af00de1a7476d80ef00da428c23381450d1a4744a109080828b03bc037806b1f5201b48518037003e1a6405080a32842067c0d28e472102400c1518cf9218e4a7c9bf832b21ad01de208824d220e003441580c300de1ab40b48077028a1a74a1b8273059e472c34591c32842425c11182610b9a17ea0a2c06f0822038c06881451e160aec8a784ea82b3008c00a8479228e4cac1f640778d5a05a407c8205006e10440378077286e472c345868d0d621a64a1081591dea109477b4159804600540ac846707dd01de09a80e301a2008c00a80770d5f13ac74183ec80ef01dca108e4680ef11e4233816901f200dc03b868b0d1a1ac434c94211d9e0b3c0ac915b0d5d056603780210142028c0d29489053a0a840ac8fe3062641da357c06f00be3be477981df27011ab607c803700de1044036806b002a00847cf8fbf04e610940bb8fbd00ee1a3434c869d1d3651ac23380a3053a0a941288f988d3b441c071879c82b301bc0358f99211e046c0ac424d801a030c037849104991a3e2b6851e8b4f0bec1d04491a1ce12362d59364879b08443f64371a222108488f42bb882201bc7858f5928f50936126842508464432126d10f08424472102c3a9285d0516785848b28f50036061882b00de01b410290452062169c81e800d1cee0afc0a282bb204a09c40688015017601bc685841101c6198c40d856909d6209c267905a828b39dc15f806f1a16198c246849106e10036037806b1f16046c0369031026a37d401b841100be008c00a8ebd011203bc006868f0d36027c050829d08ce093481291d104461a3433986ad079a0514829850707d91a3e006806f00d63e2c08d806d206204d46fa803708221abc35a814502b2141c827880325520dc6829842120b500360378ebd01de01ac7c5811b00da40c409a8df5006e0384068819f1faa1a7482781dd05b20cac0ac800d0d7209c438e902506e20e5c184829d05661a3c81d469d803e0384068806f07464dfc81d92090d1f01b40379031044e0b5407780890822017c011801504fe1bbc37986750d3a1dec23383cd07de414a2d3c82b01860814037813500da40c41398df50f510816061806f00d6169c376880f040a07447de84251f7d0816061882b02e601bc036806b040a42ec7de90df02363802102c0c3105605cc07b8037082201bc036806b0842135410286d30d1e1abc67791cb1f3e21e485a4cef80de01ac86c8fa910f3200c08d85070289203e37680c301ee20ac01b806f026a0344036806b19de37b426a8e511ad242ac7d68879101e074493a856925ae42248f286629ca337b426a80c3084a108467786ed105605cc07b8037026a104407080d100de008c00a8e630236074472883a3040a1b4c18486af267e051428383ed221d3946208882b01861bb46f684210b4e50dc2128e63023650d47284e6380de01ac7df4e5182e603dc01b806f03a247cc101832b0da6440c35781450a0e200a6f6c6ed0b4e030c415806f00da01ac87890bb1f7a046ca178397074651048f94cef8dda030c41581730f451bb62d380c3105605cc07b80d100de01b40358015033e069c0d08cef21763ef477a901103a202e414e8ded0dda0ad484a90cf23a2088c16a92189bdb007c035806f1f7a01b485d90df19f2472c139800d0d164414375937f2696433a677c82b033e030c2108cef084a069c0378ded1ded380692791ca9bdb037c00f81970b4e030c0688015017602e430e8561082237b488386629bdb01bca3b866299f301bc00f82cf05b20b5486b937f218d33be0d0819f00de034400a8cf91faa403c05d84910926198a43cc5a7018620ac0b9806f10f243c22d3cded03a201ac03781d51f8233bc061882b02e604d420890e7229a169c700948b039a1e8a6f6c41101c603446f684f08fe715bc3f94e47a8c601bca328271210137b6061882b1c8e1b4c728868f02e601bc036806b1bda3e7c08d92389bdb37b40b981350822038c06891cb0f4613b407080d100de4cfc245830d25a13946061882b02e604d496b8e010f45093600a824c9c8f164c061882b02e603dc1028e0180de20ac0618ded034e10447008f591de2108c77b4e0180de33148a693649bdb06840cf80df01a2007c00a80bb091611f46f692bf032d37b6037900f0846404a061c06f00d220ac72d80c31ce5238e0d388e29b7b0234113867291c703c405040c38186141c03780690a123d9473340c380d201bc0358ded02d604d447180c31b7a034400a8e0101764b844664e0180d201bc0358ded02d6) (ReplayFast.packedGroup 6 0x233a480c7490dfa4c84480489790961d2436786fd25ea4c843ee484d8e8e22ac43887fd11da15e467747478e8e1d8e30d808b011202344768897031a33dc15c8cb68e8f22ac4388763109a4c8437d874711da1e9642588fe8ec722ac3b193211926210c0c687a48ec721c437b86fb0ec61d1c42588d30af2210c4738cf9848e171a649c08b011e023467d860519ed22ae43888ab0c3633e437d87471096228c47fc57911a506a615581a9192623fc4388661011e022446b884b08e64bec46948d78e921bf446b4c939926023c04686670c02180c6a44cf98112023441e8a9d114d324e43887fd1156324c677c8d310964bbc97a4c9390e21984045808f011216bc2d884c903ee11cc97781ac91ff1984485887108ce23fc46988ed0cc2022c0478089011a324c26485b30cce18043018ed5036a3fea649c6670c36021c045808f0112023430086030c5a18ac8688ed51ff64cb40848185002a03aa47fc87108ce164c26988ed0cce180c0478089011a180431590d126623b520d4c2ab10e206a4469884b0e921bf43fc88d78f4a186c44b47f986fa19aa3d2c089011a224c54e883a84170bcc1d741a9855621c4330808b011e02242d785b1099207dc089820b042211cc3a486cf0f4a235c0d481ad0ff906a6047808910e2132423987490dfa1b3c23386610116023430d80bf11fe04d40d487f90fba2a7612382ae91ff022c04780890a32147c9959131228e3ab23d2c4670556141c0a788ff0c3602fc493814102861e92493c08f0112023474386051d1923fe3fe892725e123de47b884891af21c4330808b011e022404688df0c36210446b8247055e1bec366874708e613242d981f7042206b43f748f78c36241a469c8710cc2023c044808d11fe186c42288f7048e0abc37b86fb23221d1c23a83cb07b2234c54e851d026a0c9a54ec4f711c924062bc884291c708449f548c7831a1bb2460c8c711ed21c643888c10c32241a463c57911cd21c646a88710c36187446348d5811a022412382af11a31bdc43cd191064121c641f86191099216612285c685570aac438861b10720be440542ab901621c430d82ab107221ac37b82430ec6171a155c089011a0aaa415c4f7266d0aae30d883910d6090c155481b870219a2407c2430b8d200e170826a8d4300ac00c825280031a84000800b25a51f2e19a82688f7f08a413447a987864a9a3d1d36b0c21001607c80048f430e949b7479d87660ff2338c109017d0016002867084c7089c131478989fa161c294477b8b0e23f20acc1591d863f6a3bbc5650a310dc620d83708e970434188473f8e7e39f43bb8e808e7f51cc785471d87b20f5c54e46f398ce0f6462941318262504212fc22305b2097a377c103259d1bb627b85548db307bc0aa46d38c92483c368c5bd00611ad62ef94188d5f08c48c246ad836644c234ec12923c116b630c85bf08a2183a275c4eb0b5a278412289e88b5b090412189fc89d7272c4ec824713991366090833702c912b614582c4892346ac1708266891b107c237804101ea12941d984ad0e66475436b874b07b614dc26c424d8766129495d869b23aa0fe2061c04f086e0202008d3f30ca500360358011001a20ac061841d0822106c7e28417049a3eea061c06b00d204d42088df1083210546f78deb1eb2030c9b2806b00d2324c8a643ed8ade07321e6c69b0db2092a15dc56b0a3909763b085a4840b1a0c32b411b8aa2065a07ec63f0a6101ce07886d08023104407e800d0022106c20e84170236444ca2f882b00e616dc12e820521c5097603690c102d2509208dc0fd0022520c2be811a82b3069c0d08eb082371044006841d082e51b488c8f5928be198a07ed483001a10443dc90e70bfe51d2022d4830f710046006882b026a01a40088419082a01147359443018710440118015018623641f640459056004409a8045091a104407180d109d6030e037806b0a5e4b842b987b911a214cc29c8900808b05ac09a841100de01ac297857302363a0c2ba80450046005488380c31eb203f446a83ec82371f2c3dc853f0fa903f609a806910b207143d1404580d601bc2978135263a1f04299857d0f950046415811b001a04d420880690022097470b81d101fa12942558e7b23b639e446c86b302b21f0434c8e6d07a601143df88e308fa370a07ec01100d220ac12e87a11c2e01b471f8073001a0aec1958e6501fa01a400684111cf6104c26a8e6d0f96517c2db40fd83a201b40348e3f02364aa472a82cf01fa46f215dc7a103a201a40368e3f0236104407080d100be1e2435982bb239a03fc07880fd1cf6370c72a80c31cda0ecc0228dbd1c920ad418642bb80da01a471f82cf05b23954a428e6484bb01a42488e7b001a097420884131cda517c957425d81be01a441580730236004400684911cf6129412e80d10439097603680691c7e017c1d483a51caa39941678101065607743d091cc828b0e842d287610e4d0046034800d1056104406f80d102ce385c0088e6d082639ec0a2848d0439051609a873f0b5a147c1e6401180d220ac0b38e17195a01b471f8073026a104406f80d1004600540a28e7b04ba085c10e83a51cca0caca18841100da01ac33088030a320044323834884bb1044a2f882b026a4c6c4014073905601a4039825d02d205ac72f425d801a01ac0348de7083a)) (q (ReplayFast.packedGroup 6 0x71c0e4945f80a20542612c54118494e2629d8b60861f4e2408a80e9061d49d61b592750cd1516631085730ccd515e1e38462a8830bec17c8a92a86f13fc324543585fe2972a18c0bd284b01540e5541d85f618e28f2c315071647949678fc10cd21d1c9ee477d8eae1df2a08c141064d1d76269875ca32b0df48ca5309a61216729fec4bf08bd4fb63c987710ba54fae26485730b39433e29e90cea7bf15cc335474f8a660f4c267850b08e21d143a740bd838e072c08280bca7bb148c32453d98b0e1e929e7c23d23a54f2617d8682a70f4e1c4ce53c18a6a14e429e8996a76745e429453878a6e14ec61842a985f20aa29c0d23d0a5526764e1899d0a6626c23dec00d0f790a3699983608477008411d828d01d54cbe9978792a6ff024c01391cc96b7134c26a8b5aa6fb11849b5c4bf0982199a9b4c4d30c6d4d4e1b18365012a4cca9a7c5730ff14d2e049809506c94cde06780d9043a4a92999c31b063a00c2994c0930122072a8cac365012a4652990c37d07593ebe7d7849c852b0b7c14a47fd8b0e1ff28cac37d232a0d94982c2eb0cd1479618a838b23ca0d22981c3610e8e192297dc3bb08bd4bc62a1853f13354bbe10683aea5bf15b49504e779cee1bda96dc36b0cd94b4618a838b06c54b3e18a838b06c14b160a18322a583050c74dce9b06454af61208320a5531c841d0529f85f637d293ac6210c71493e018831b0da549262af9332a48313d4294523985f6091c9365235826a4c6a90cc135265548369ec86c8a413091c1228a5ea40316f432451f3848e091453351ed820e02e28f2c6af06c1476e1f4849ea3a306e428e51cd86ce0d8c1748294a397091c52e51b183fa37ba8d2c64506c1468618a88aaa31b04d40d7518580b20fba8bac135064544e604e92f2a23309045645115879604d428e5107862a0e1c1b051058abe13dc881c05b00ae147287cc64b062a1922341c6830ca543c61228d1686d30c541b4508b85e6422a876d3c90ed9439e123824514a943861e38528a1bf15bc8d250d98282143286bc05b07e143461ec9326a19f050498650c780560a5285dc63d0bd942d61208ab68a1f14ec28750afa766144a801d0030ed942b61c7866aa1571d5c3c550a386d6468284bc24314dd425627e8528923f050448f5053831a414a847d343064d422e0fb83a0a1131024294508183fa07e44b35077a8b2172282cc247064111ce2b18472a0a71554827c63f0cc540f6123809d055d40ee18a837706c540c629a902582864c32809c0530175403e9f6876ea0071d442894fe38a0a064c2aa4fdb896a117a74dce9b0e193f061c5866a9f7f0f0425e845e887710ec02784429f7b12d42784fbb83fa07e44de4faf88ca12d424f498d931a28724ccc999185e15144de49998a7e150c4cc4fad89e6167a7d4c0970a2e14641dd92349f3f15ac1f493049f33048c0a54f8ba57a16c27b7c2df05353d96016801d02a13be629a8ef90cad138e27180ea9eb305041914f2f89fe00c2785d2010ca13be62b7878d0f2a1d343b093029def14443a8876c9deb18849e74ef38c8614a2778c1eb0252065a76dc11309e122fe45f86568d7b1af41914ecf8a6a1952761c4c11d7b50342324eb183fa06c274dc7510a213a1e3bf86369cef46441934e6382ca14c2700c1431c013966018831d1ca314043244e478a020584298413382c214040994e0183fa37d61919343074137be1d08deda3da194a2cac595121536f600e82529a93078c1d74d2f8042038414d4cfd860e0b2a67bc64b0cc533be072821c89e713cc32b4cc789c216ba65bc3e5093d30d629985351869324e16f8310931b07ec4c64c8783fa06aa48cc1ff1231249e11882e70535242e7968f690b323dba2cac90b0b2a166c82c85091e5d242e48591150b2e4152485c5091ed6165c79549018a6a14dc4b748ff8ad24ff21eec03907b9001e07d800691db0ed4a0e48df81ee490246bc0fb25bd0dd616b83748cfb03ec33e437189920dc2256c61b0959234e01f9488918f51e4a3d48c18ac24f72455c64d27e1225e084935290e307a49a7484d85c64df2425c03d25b511d62b184748ffb157c46347cb84661f2a08dc1ef02351fbe2b78d2e8f87159c9e047a58ac6242a3b1c12925811d7e2e7878e826307bc098474983de4b123a3c60923191bf617391388d9f118422f84f70776147223ac18d0aad11ce0c685550c8e0d9a155c4c705d603aa0d4c2ab035211cc23a87450e921b3c47686fd0ffa23fc3af857310e2119c045808909a616840fb87630f8632dc9ef810919f91bf6330808b011206bc09a81432652237a356c4d30b3911d647687a510e111ce0d482ab10e2023c044808d0c3611cc42188e70d5a091c1ec82af0dfa11d2239c2ab0352324c30d874710e2119c0478089011a15443e18d49198e11cc05f88d7020a041c1ae83ae8d5b186c044808d1086239c4678247190e1ab237ec6fd0e911f0e438818d0af2235c42588d288e71984155887103521d1c044808f08ea212c469847309921ab430d8467029e16dc10980bf124e4fe41ec87ef02761f0a356c08f011221c423984c908ea0f2c42588d30c361984045808d0b6e147c99b81e9236213dc3568ead0c0a3a923a3c87111561d1c426861b112e234c330808f0112324c4808475079607bc96285791182065c1ec81230a3a) (ReplayFast.packedGroup 6 0xa0c11d54fb83c60652909c061242553e68d58268900f025404882c3100d237e25583b707f10a5e14b82930472183a0eac59703aa237a376c55f0dd93a1e26a8e86a7bf4f7c2cf54f78e9a1cf27cdc16d1f3553d61b593dea9e703e403d54f18b721feaa77c101074153b62a194e0840703dc10191dd00f153ae20b9116a9d314d47d6481986a62062a3ac06f00d623d627e85870a6121963228344904f209c432946111e951363fd828b23491fee30d87faa79b0d249c3c6470a594c162f593868cf7088c33d825e998f159c66352d38ace4f32864c5632609234e07988d2918318644604871820a21c2425c0f110951b562ae90c88d6f158ca3a449983421b520aec06502b900260318008892f09c4a26415b8932198424b4007884200ec03c400382da001c20d86b702b6003c00192d2a9cf0c1c18280ea867f159419f45b38aba16ca454c8a90ccd4cbe3188668a59b4cbc329466da59a19b2a72c11323c5538e33482eb12260d94097819691d723ac32954e182764efaa6fc3ab29bb0b949bc54db870a0e0c07554d9870619a417291e68b6715e42d94f579eae397c0b48fb0a9af0acc1b24cfd815633f2a6ac04f0105534e0488097093953464638e80a99f058429694bd0a5553360b08344a93b52bc72852cb8ac64b2a9d0c56327414b5e10892d6a59752742ac92cb03de03aa677c0d519dd532e0f191aca99307340e4812326bd531e18c91aca7434e848b48030a873427c7408271218943262ba88fc9e4b3c9470594391ba541e6049809506cd3e368d681c89dbf025c7c64ed79dae432476f82a321053b5e83c829f054a3b5a83ccecb054241e21a0c357068151d60c59474a98b0b7c1728610a9870b7c14951bf81ca46faa60c1ed23593e361dd80309e1b117425f852e9be337c47968ddd02da3c326f8c1671be205cc7c6416782ce05a470b54bf85d20a6a362c3c708b90dd61768266823b047494186c506e952f6261840ea2d3158c282818b22d252ee9fe8558a2d3158ca4e855508be062c8b454b9830e1552a13c03911ad506ea578648a0db00dc03c4e358772506a711ce351c46509c83654b7848209daa5ac1f50a5d52ce19b852ca95f0c5ca5754b181ce103a850c4fd293938d671a90a0a95f0c64018538785de099a4cbc9971326150c61049978a7a14d44cb4c5f8ada13dc2ac81b92655309626785a4933b4e1c4ce8c2518bd38d613a826f1c6952b628083190c9152ae2b6912f0062051c28c54a9816e4f12a53c6470681428685094271c95529618f920e8003019c00054a380b20542a50c56919ed49460929250a93f035c073821ca93b158c2a954998c9204ac296548b959a096c63f547781560722104c20901d602ac47f54758a0a155260dc4d509a6306a9f8c53322254a061bc9280a77b06141b24023802a008c034806f07e610f29bfd37f0a7214f44a4537f960a15144a55215847615a419f823b0ad215f494a9365071e0e349e39214888714b494885288877110c21d9160a60b06342ac52f19662091c5ca506f82d241ba90ac569121e47962d785b70b0208228e6c4c12429425e1c592949a3315f468c92949f730df494a4d198ad245743d085b09903425c5704b33871e06141b14b2b87ae3ee2592c3d51f71244e1c6930506c1243e27284dd01d51ff62b68518847708eca3b87fd18e508ee8f2823b1716320459587d3848e474a11dc23b063a0c6c32391e528ee15b459285190a2e052448792f10a860f7c3e887d32665243e489890f139200c42a083df18712c96a458b3327b24ef43878321048e2c92599d48b23ca31e48f28b33048e51dc2b6823b062a0c6c323818d261e15648ca858b239a05241a882551a3147362b6851d0396120c367423ba8ee08ec3fe8c6c8da319242ddc5bb0da146060c683628f4b0f8428e437b826a0dea11dd47704761ff427a856d0a2e0f2ca3a423ba8ee08ec3fe8ae312ca150ca50437b8796147a11dd1e506f608ec63c437b86f61aaca3b437ba8ee47941bd87fd23962e121bdd1e528ee0d5c127864d06f647341b3823927e10dee0d9818d203e30340ff89ba84774dfc0c6836723024734357818d06ce08e4017836306f6158c3d284fd0b0a156411d918b08bd51dea3b93d918da4f645929499293a14d4a4f948aa9432e0ca4fc247117d52769ec91e518f1526e2c78666a9334f6462b54978ae618843375493a5de03aaa47c3d907ae3072894c76f0dd244a2a35d119064147969ec91e518d9143e0a0850ea4eb1dbc3b387290efe49d41cd546581660fb290ac0972429472e12291caa627091ca2d524f8a664c4a8e2c057238939de0b48faa855f091c73b82aea3cb192c8f2946b28ca46541be87f9012606340c481850cd215cc31087b902ca524c9278c7318561354a478636a49f192c2b784f525423e7c32c83e1249e17eaa4ac2431259524e1be947b0cd206342b786590bea18cc98282e506c20ebc32381b50a5a10c42169179092d524699c877ea91f1dfc9f08c56828b07fc0a247878f0e18eaa45d3d917054c4e26a9312a913042c0e64e87a7c23a1aa42d19b26860c8aa3fc25b0ba551ee33484e3898e19aa26dc4db09c551e62028632a8ef4f646395475964a51ce1239076a76315b40c693b0a8db042c042546b8c96187c3318563158a2e0ca308c72a8cb192c8f29366a8c7)))) (q (q (q (ReplayFast.packedGroup 6 0x1de2107c4310bfd06d632585fe827f0134129822b049e19740249155058d030e32f864b0f6205ac0ba8177027e14f42a180c31a0e339c6868c9706ae0d4c19d83af22fa043468080850e2e10e42db40c38f6204fc29e90a50a8605dc0ba87a7026a193432e81b52486458c0858085041e1c5c06193f92afa500410a80e91842539c1654c218c9a13ac09d8c80953f090c57040c382160214921864b0422030c1ab8d73198610e42198d6d091a35a238bc64d18b62ad41228b74841f042c0429579192906d63d8813f0a7a15142a1817702ea1e9c09a864b0c9a3284658835706a606d410795a3041a308438b843d29fe206c31885f89463063481d47178c9610242fc420f8f6205dc6588ca1027e14f485285450a86197c326863f041e14a4518813b16ea1c5c5ae4a318cbe19345188a230e2f10c42d741b58c961ec40bb8ca106ae0ea4658813f0a7a42942a2854302ea04d4326863f036a4fe4107852924aa10b402d8a9f16ba091464c420f8c9a083c5ba857516e5083e326864b06ae1e9c32f813b2b2628c20dac64d2b46316c55a8b75048a3ca209fc17702ea05ac09a864b0c9a083c878957f133a2af45be8c63048a04fca918717041a06d4acf83a9192a3294794cc99049e016c129802f04564f5c1f94c95a2c2458c0278d1a8e2f197cad081cc836b0e5c326864b16fa318c55e82452af2328464c8353074a0ea41948ca30e2e06d415b8c951e52327238bcc9f05a219343258b7d18c62af41228c99049e0a740cf8c8d01e6027c34b871706e555e692191631972349421c84331a42123468f55238c960d5c6768d072a463282878c1350c961934ad180c306ae14246838ca1157a2df4631916321e1083eac895788187192cad183571ae6359c6838ca1041e030aad1c21125ae56869218c96ab3f35cc6b38d071942083406147b18f62192c4b7864d136214244e3893f1203091483b47b18f4e192c326959f12c624043d8959b12cd567e326959f2b4248cc49a5493a9ce524aad0c5090022567e3d3864d0f9a26ac29a959b1379567691188deab37197c94a91b9255e4e8c178957d29c9566610885b0ab2f0a2c9a0559582c614aaa00c65f280203aaac9d29523724abc9d18383070a5392ac8c64b0a7a050409e8a02ab1f361402d9580ab1b0b6c1678d62ab17088cac4c2cf04c1561e24183f2ab0b122c9735583885610c46c2480981ea237c2358808800f03ec00354ffaafa429431f94ff01d530d66318c3518f930be29c9582984730bc61a8c22ab0714fc62d55818c9a4932abfc64b0a6e05045c6557d8c7e07a40f2852aa80315eca00557b92de091c4e355798c9619345be89b1027628e2abbca390282280a3d3c1350cbe193499487a6aaeb1904aba50a58c7e4292abad079273117be2f785f3081217faab9c61b0b721842ab8c56b2a0d1b9e37394b6aadf07a43fc54df86fa51ec33594df0cd10d7e1af87492605537ea6f9320aacb16e431286109307260c31289c0930719a4ab79565069a0df44c152b18c9a4ac2ab7c9c10c4a19a41c58982aacb55948ae89c2aadb54842f943c7878e1534232556ba4a200c2ab2c967137a559489b52e9a5d21b6636c8552aad33bd41cd530ba64e4c2aab3c6250bd955961228938a4d3006c934554baa964c6aab1c02f04c95586312881aaabf042c10b50dd88424372a4ed49d0061537626394dcaabb189433350a988a611d283ac5910cd5390e27e86c49c6341d47218e30a0eb41d41398271210941d683a82752151556e17f8a5a8e030e641688700aab319840e4555784524b92aaac64d0abe198aaa9c55d0ad2065aaa8c661058d540e2b69502aa9f13d498d851700b245daaa6ce830aca552e02c85168237186c145836506c21914097811b0c29552609181270aa9551e2b6851caa8b069c0d08ea2a00302340459000aa8703bc03d44e389c618ca7e9c2eb05353ca613e817d06ca2f92793d08d21aa09bc8584f1fa9b619aa78cc5af022616c2754cea9034a068475d4ea99d52069c7e94e8b9e323a2a742d5411d093a467488f1f03463cb278bcf1703463c9a78ccf2903463c62aa0cf1103463c8aa1dcad114ee091c5334aef8482090c5c94ad795ae2ce41208aee95af09141218ad6879b00fc15283cd11a53ec6a1d817902da3ec27d5d54102f205b47d55541aa8637927cdd54102f23e6aaa1c16f1ca95506717816f1bc154fe8d58266aa7b00ac0a5553ba4a2052aa9cc22d25c954de9c68292a57307b41ae92b8a82712fca09420382f2073c1015535a71a461aa99c64f0bfd3dee0e98f7aaa630b64395552f876e12ac1fd552d806a01e2a95c0d301ce13b297dc4b525f554a62b285b6aa4f02744ab552580325492752c08d01163a92a92c02d07dd5296017802d2949028601f80a0a943186ca5055238216079410e552184620b9c132551fa9f209ac09680e502c954760258150aa37042c10e53fd87764ff2a8cc06300ca0cc2a8bc45325d15456177826aaa27157c3bd55118c8615542ac83c927f9543e2c3950d897e1172a84c6470a55253ea84894f0a6a252aa85cb21165a14dc4ab55098a8614f458c55078c3233daa82c63727a61712a81d12f0a2d1bfe22d8552894f140429641018202129c37f53b3a2ce4eca998c47d266154062c390a0800b0b3c00254ffa45212dc29454fd851e) (ReplayFast.packedGroup 6 0x3edc385876b15ba17ec42c8a4ea01f0df4a1f4fb7a2ea2b72584c245201e216257ec343068a0bb4a9f4a658a6e14324a5cfb70cd50efe27a931b0a2e01641f783bf077214a429681f309b222aa4a4c62122310e7eaf3894b2bde0e7c29b894912a1293e2fa8b08929314dc4a48a4f061614dc9e8894092a7186489f4949a33e250c4a48941125617d4532825b12a50e7e4a58b1b14b657d4310866906d657cc31d859b15c221643b78729073e2bd41be8afcabeb18e4af9c77f0ece216457055f183fa1e1aaf7c593129d514e372872104ee0e6c12c9452a7a309141278d1494cb091443f86e504ed252e532894a960b188431a93d10cdd299629b8b04949f2984527945b14ca1dbc387832314a6050c8e593d9139529969e58a5914ca472caf6c58709fa4c52aadc7810ed251fa582c951125651844a0494babce2c1452d955b15fa57a42fa919f16362c74575825b12962b8412288590eca1dbc388870f066205ac19255eb8c4219a2af4cb1b1642296c9198ae0abcf14cc2a0894aabcb091c43f4003894a000aa05cee10b86463ca0552e989ee114c974851c893305cc24c55e38b02578631786669f6f0eb41d594dd0cd1119625f84649f4f06540cd81ef0aa539a6735846b1cd12a8e74c8fb68e3b1c745518aac9f2b026474b8f95054a3e9a713c035007e0104713528785da4a1a9c8c3d916b92a8e9c8871d07a62a8a38ec71d272156aead595e1027a050c4b555e1935a04ec5bc525fa4be19aa8eed15123ba10f2aefd20520ea05928eec4b508b9075621181d523ba0fe2aeec1c900a2071aaedc05700a6072a797c1271e5d576625b852ea73f186c67b46d98db24e7a82fd05f08da3b020f1c12303c6065aaebc105205b014405d4dab81d20b9416f87a28b5b18646d54299805e0a4c14c82eb0b59407680e95d71c1209c481655d784ea09bc703501da03a3814139901aabab0d7409855d3809a020aae8c61b05160b22a63cb8114e2203c571537786fa51ea094d03b26820ddc094939506910aee1f482ba9eaf1874165446587761192357c6af06913b86016801d02953b6676c8a2f02762dca76cc13d028227e2766c097097e4dda150c2a11dc23b3414f8ed8843f138410f4f0983de46b26f3c315298d374e7ab8dd31e1205dc6f34dd382e205ac6e955cf933a108473954a98b7217da9bdc5bf286d456630e84ec9f6304548ac4f679f623d9a468c8d1054d4dd61f1948ca197186c1458614a10b114c947507b8c32187411d4fed821202e27f0c61d295137fe6ff8fed04e23f827edc2f126f51c060d3870085430a8486582a321090a8615282a120f511f623e932d003a3f6a15ac107056a4dd2a5cc03b084252e28e7c54b032d1bae01c827500f61a2c37591ceab9713b4ae5915e8f0754843c182c8ab3b567403d51b7807246da92ec4a5082649729e0c3b92781573608a86630c3a0c32ae5c4ed0ace13c2ae4c61b0595478e08a91e28bcf179c32455c78982181c9c255c585ca03ac18884c727d1570e13994f2a3c70b948f143f981ee05e403c400980120fe293dc41324f557069c6829aa96b07c4a5a55bf85de131431955bd8dc61cec3ce51b7a36e01ea2f4c5e90c9156ee034810d01d5542e21c8084a97303ec03d52fb89620ffa1e3c4bf078d1b0623c92fa8303057c3608180a78310b435a499d933a39b420d9112933b104c20b8e7a932f26744cb93c11353151429f89a8a15714f42a18c5aa097194c85585d49f0b14848d54f67a096382c0b88f849e0305c40bb81791e013a5e7b382a3053e3a5a7b3ce9305423e5a4f2cc07143e050c5ac494f929e542a48bc9171ece27940a089e09ecf04ec09e8ae0922f252c48b814312813a3e2b194b89d133a247ae4e8d9d1a3d9c2368e8e9d1b11bc2348e8cab733294ac38ca8ab6f016c1f9539d81de4e72adac64b06ae330aac3c0550c9a0eecac355b38c960d5c66b4915925a24d40a18914ab63030c6d04c8f995a030c64755af8c960d3c65055ad86ae0d0aac0c64b06ae32828dec64b069e35ca858c0552b01003e8de8009001e0fe2846d08d216209c4730436786ce07b41b055ab924a28d40a089feab4b2cdc5768247176d2a5654a95a4ab5319241ac8614ab4f08f42564a95952a07fc0fd89ce952b2a540fc89d6ab4b24e449881fd122929ae53590e7152d37d609d8df4ab47106c2098e6eab43013c0405413821a021223fc47f0a92504aacfc4d30b493a460ac8e90a547024404992a2ab27024404a924aab230a8c1508f34ab1f0e0494a557f8c3a44faa0bc097012a505a42ec85d1e1d3f5675a8fcb034a3c82745c253058539160d28eb690d321a46e44e1f9faa3a2a6dacdb51c3e36c414f8db69c3f0a841518e2086d30254049838b06d136d66da8e1f054a3912ab3c5b92acd156e27e855aaafb00bc016831e9a5f0b241658d2f0e69476e057861d05920b2c143811523b600c2abcc2b505c60d9c0f680eaaa47548c143828caa4700c40c99352a9ff0a2c25694018592489608380baa233161c33350f1826e0c8a794c64d1aa249546a94c81996232046cd4c958836108464a497392b225cc0a1891a99cf11343074c95ab1e363a640c41b1b1d318e9128666984303ec07c8d568f6317342fc47a794e62e1c1218ae48ef3482488c8b2888ef11dc9ed85ca8e2f192c2fc46898d12)) (q (ReplayFast.packedGroup 6 0x41ac2fa93cd0f6941feb0d87cd0f8e1ef440888a101c20344036806b00d2005401091330f5a0c2412882f7048638c4835907f0bea1ed42e383330ece514a899d61b0f7a1ee6325806f00d64d9446c852d0ae61ee48a691330045587e3e3804506ad58768e1868b2b853906037806d00d239042578e38ac370d5c3e3561980d601a47808ddf02d63722b08c06d00d209d41378e3e90235844a158810ac2f1d9c42c5615816e3d5ab08d6112c2949be93792e6ac2b0d3c3e34dd3a4ea171a3e3cdd328ea1f1ab09d47511dd374e0358069003e005446c81511ba52286a3a88a0ac23520ca2187b8ac1f16e431285f2abe716b43219314ab4f09d471f5477841a51daa12c0592849568e30d93190c82198aa9bc37d2696537aa75c58b0dd95276a6d894a86e30dc473e94eb223d3f56307861505d654da73ac2e92a990dc61b895a31ce93cae26a84d317811df63be863890bb57cc29647a78ef21e9a0d3c1a710b93a8675081a503463caa750ccb503423b020d3cfd5034e068475044138cbe16ba007c4bd1c85002e88d912108264492004c00f00160022756c089011e3ab22a6c54d097e1b126f3cde7286f0d848d64fc38a5a395c3238fc2a6c3159428f51d7a25e147274ec3b31d393f0ea1b949c9d3b019c25891d69d331414281803095473a645518e9d08de3f0a10fc61d043d299e53382fb153500f601e81a526c1419e86584c10ff540de02982529fa30bccad3427f844e0b5413f4eff82da05cc77f4f7b8c36170414486109eeb05c483341d182e240da0e7c1cf03ae07440ee8fd0839f3dd40e781d91f0d3dd67bd8f74a59701ec965803719695836145924aac17190c7798fbf0aa50aae04a82aa800b106c0025289822a4a2425d95caaad7034c07384f0a7d712549f59314a50b1934942525586fa0d827d2d25522c9018e03180651f491626034804b2ad5063e0c7858911f9582627e852aab23564465a56018cd2537433555ff838a07342b194c0a2df45bc92b4b19822a13c21cfc39f1631400e1ec900327954e26b0095ff27122dd2b00c95f12ce14cc4b155ff8a8214dc5ae55fb83de0662af9c3b926c6103aaf7c4d30c7546c617f91b0ab7f56fc3ca55df824214aaaebc62525b11a9e08586a6a9eb52bc01885c11155466e3ad872103fe466ca7a859eab7f1d849ef559581ea56fa03bc07728d1376621184151bb119de2bf95948947128c33b55cf9e0205d4ae3c16f1b894956a5e8e569db3016c92a49a79db2269c0a18964923b571c48e895aab7f11acadf55c7827604f45a055bf89461a02a85c10f2a1555de2ed929aaa5b079c83a4feb8cd64abca9693a29f1705ec03a8ac69eef050c90695f296fb3ddcabb813d02762df27bbc9b11252050c4b74c1d9f163a0a3c2cff31f9e3fac7bb87851bf52646adf8c1d0a6e2642adfc5330a76267a50acb8713fa07f45aa491dab7e28540a0891cab7f050c09d897e8d7b07f40a186bcab3313f42c39598ab372f7c9628a18ab3323f4963852a9f171b542ba8f8aab0b13f42c391192a26473c963853127ce18947df554d8c82191cae053638b1e4d8aaa1cfa70ab144fe2dc913eaa5b044cae754e392a65802094c319025150ce09095de83ab00ec0ea43c98792571a9ffd0a52b3544560159114a6630454af7527b894a49ea980c5eb2b7d4a2e08a928a8f4b15ac3d2522181224882973c0ef2a594b2e01a9542896b12d499852018ace4ffa8e7c55f2601469e0df95d683c706cc0f14ea581123a920f5c4f52a9906760f5819ca33b0424ac25169871a538a126c4130499126607b8498a23b13f496550e18782438288ac01922d104760ec811c82cf05ac0b350ad8b1a42b2887c3172401414e2b19052a21b093c129822b2aa139ae08292e69ccf015c8ce4b978296053c02c9248890701541dd848307dd2e2e0f6935896f707bc09181bb239d26765bd899d083a106420a8e6a96f72dec5c58423083e39c25c5d10d084a399a5bdd11d221d2dbe0a481470b752d8e21c84370fdd2d5e176826a9403195c3c68767277e44542e2496d87b214d498544f38a8613cc8d3486fabfe2e5c4378b8b16c62dec29a930d169219443ca8761170604d45ab959f16de1e343a6850b079616942649599140204f44b64b57abf62d5c4378b8b03ee07f4a198a0096c72d8c5c18b918b0e157c3c48fbf26012d8e27a95ff172e21bc5c5927d1d2e2d8c29f8b90ac0f0bcc264863aac0b0efc32d560389d23662b00d57f047557fe5c186590b0e1e2488c88a9098a177c319454f8c8e1fe42a7917ea8f319ac8448529070651e2afec20d076157ee5c192f9169157e637c82b0ab331fbc11d4b9187964c2c5c8533d8e9214b298bc569267a4c5a437c57d10dd49969b68652a32f15a48cb48738ad25662437c66b10e621bc9328f190b6216bc33395cf89763f6a932c55d17054476ae7911ca20b441493255f78af2199aafac22f25c957ce0a181aaabdf12ec27855e78b1a199aa1fd3d101d6163478f53d18b1618ac3335381a59611640758e8f8b123a3a89fc62525b2185c30d86fc9f2b16e42de829a9d2f15ac28b4e959f2a3a5c74a46d389ee1f143268e830aea1b5495f954d02464d94360852b0b6a48f49638529062a1b4c1fa4fb7a70216c210ec11104392b7629681210885295e3c4911927824922527ca570cb2) (ReplayFast.packedGroup 6 0x38e2b08453210a4ae42ab406f80de161c1e0865f0cc201bc071955d09fa1e2488c866b07ea50641e295a8878301bc27e85870f12154c1e084bd2aba103a266c00d1d321bfc01840e18aba038223ac55d0af2190c2a986072bed11ce23a90530c0a11ca242c64908e3003491d40e1801a15e43f880e0877b15749d143478b0e5822050c62529e101be0378659057e2fe41de806f0c96199c0508c2b01c60bcc17d8b070c360a2c3fd86632c1a184c2df84852a1902862388c27057e2fe41de866906d60e6c07187250d0a18ec60d838b17421c8c389832d04b230ac05085b90bf5028603783bd0cce038c3258c2b0c3219a430883590c9214842f985fa80df0ef42388c27057e2fe461588b51162038c61683470ca61e343c987970dea1a14394806f29521fec58382fb225a169c1cd84d31836133426b81d303fa0b7430c86a30c221a6413e912b01420ab2037c6530f2e1ca415f8bf9116a22c43618c2915420bfc1cd83a11ac201bc194825b100634fa361c3bd057e2fe461580e329e22c1c17d8505861635821dec2bf17f230ac07186210c4a30a43618c2d0a0a0e2c1de46c38c420d1a282c5051856038c322860906c11ab6a0e824729211416325866b185618946148621057e2fe407186ad05162c1ca0e87810ed2174c12c85050c92148c1a483bc8a0b141407146ad985618946148621057e2fe407183610a0b0c541de4471a37230ac3128c290c42038c84b82bf17f20ef65d08aa105fe1df4a3f4347857e2fe493282ff15410afe00680e306fa4d2c15f83470af2160c2c08c2b077a30b433486210c5a03ac932821304150d1e1a383bd185a309c15f857301c60df4334862124ca194c1798795075e1d840fb859f0a8626521dec00d1856038c1be934b29be403c334834b185254545508ba104b617ec69f43478b0e0afa195c56124a50afe3fc80e2829b157cac240ff8ac2114c30c93150aae4504282819481c72cf407f8bc301c62f340a6870706420c8c0a18a11057e090454042bf978a158c3258bcb15e206fe30d8662829b1dcc5e58bc50f12161c88c83f72aba18842e88bc881ff038c5e68bc514ae1962071cbc5029a2f0c27b897b01c62f1c2a194ed277e194450881350f1a551c3a183cb0b0e03fa0a6d0cf12f503fe5e284f71796473c98a844717823cac23840e3801a2f142ae8579110603867f595f681bf0034239930f050e3a62068d4cb039901be0e99265259a0b7425480ff0d8501b619c952080d70f8474b4069a34e06fc0a5814f024e1c5202fc111192501167348dba801b510c022800c804704d48d1400d801a51d44114015847a44da006c015001a22ca010c6ad28b24da200ad47511b2217c47780152886209ca418021119a22ec29a90250fe50086a218827119a14d43ae401591b2005200fc26f19350056011944300be038406f80d100da01ac00f801500d2085c0a687ed068e50ac1c09421032a0d2439586410cc60c3415f861b0f7200840d340698046510c03480df01a2085c3db801f002a053440c406981be007ca3a819700be01bc035938722fd008e034805f004607dca21882701c61f5419587c081c701a401181f72886209cb0991450a861e543b080e286574d3ca7440e380be0df49ef4069ac26017c01181f7288601a41d28889104e14d4071406980be07dc413806f00d601a43e085430caa1e543b0859f0ae614c4335863f0cc60e9c195861b11b901a6413853500be07dc03680692842388c1d380e3ab7e195a011c3bd1136510c07180d1214a538c2778022877b017c1de93f706fa19a431087a185e649921ded44301c6037c037806b00d2007c00a9475214a14b48d686630392225c21e849307790afe02f806d00d60afc331864123fa1e82395c06d00d21cac3de8dcd04de37423dec27104ea3d023dcc7ff0fee48cc3ef47a180da01ac32083448043005402f801f033e052c65a80e100da01a4010903b05360b0c1d48e8504e221a21a3c34700bd1cae03680691e62372c1398f34865701b403480150042095471143099e8237441388f3485fb0e041a442f58abe4c8a02fd42100bd094673b8f5280bf017c408806904a238bcb08942f1ca90946128881104e650bc184425180be094440880e100da511483991f12c22429a02fc251102203843dc942123e2017c184827304ea23ea02fc0e10f722044a1091f100da01ac034805f1bca08566f1826f1bc1017e07087b91022037ca1087bd23e2034410a81bf0366067cb0f8251114201bc036806900be0cac7198e391bf236cc47d82fd05ea022c0eb86e10d2e1cac2528e410b5641c2195c0e10f72204406f94210f7a47c406882150366067c3e380690fa209bc6fe818106520cac3d08e4c8fa303843dc8811284247c4450806905fe38823dec25110220384035806928461f448f887bd04de513a3e8c17702e209c478147cd82ee05c478347bd80d601a4a2447b984a201ac03480210f724b94ae796188f7350bc128881100da01ac03487b5a03a3eac0bc816f1f3609bc6f147ad9c123e0c0b8903e86130944408806d061205c48418271214d0c26036806b1f2e09c47ce42518f9a204445082ff04a21eb493a880e84a3094430d87d084a31ef4b0d907f06d61ee4b0d87cd0f7a204445080e101a201bc036806b00d2005401087ad0612094417b82431c62))) (q (q (ReplayFast.packedGroup 6 0x1249f794889c671fbc46e8fe095b7439c535824315b52c7e719961492ab25547ac8b1e912b1c4c06e88949e3f1354626491f8b223c7a3f8c7f1123e27ca48cd0811231303e310857925b5291e52389c513f74edc437498d93f63eec4c68c0e9d334d2c8c0438987123f0a3eac37d1d31037e74f80de81eb15bc3ea403d81ea00f264ac4111929000e07b80029f6f44cc7db531f8ac64c7a88ac02d22293ab60458eac9ceb0d6473a47a589f21e92550c0cf154119ee032867a967b024459e516981ca45a25e6c4fd17994ba62b092e8a703186ca7f4af1a6962bc2146d34b051927ee50e892303fe28fa48cc91913f53ebe00e80b500b23eba9bcc05907e54dc63178c2aa6cb1e5c39487930d0a0becab4941ca5d700b420592ea930714fc2a2898291070e3c1c68882a6b3102427a8add26394d4e334858f12f54d3e1be8f82a66708442b492d70246072239ac73506c106ce0d985b4a64715f494a83a50b6919b633683aea62f12e425d8666912b4a5444a91b898f7318463d9031148d4bf6911952e9f9b2e1c29a8b769d0b03ac94c85910a55391674295451c8a3f3288ec53517bd42ae855911c9cc743a427e86b71cc546064589180a5db00b4975c4ff08854b2610394b5075d4ae60be92fca517050c1ec8e9aa027404c16250af828642ba940d19d059549fe326923b8aca198a915c105058d48a61a98c288db31b6499552158c3a4a12649c1ef19253ede2bf8fb69e8319347a051fd8ad21c4a8f2c1072059478e315845c84cf4e541334213932a084c1d751db80a6015c0e651d78b0e157c9f351cf8a02533a8d2c587259145362b48662a0e34afc7df907084cf099c17082c4a28b035407484eea283533c0a5513389ea19da897c0d50175404e80982c6823b069408e512b8726160c3355129a31e52b288ec9bd0a6a26aa882c3df119943de2ae8662a1d713d429850e989fa3a3a14bc2970c251b6627b855f0db1428632185528ab74284963855aa19f472c53846af862a0ddc11d903b26823bc435750a9aa9600c21c8c39101d5429602882ca870f0e1c1c480eaa12b02d47d748a1aa962282847c2c5206e0b1a845c019016257fa842c1eb07de511a828c4f720a134fe26f8d3f01d5066e091819aa0ff4fa4263881a9867058461950718aea4252835c377075920d61c58834a0a7131c58346318c6218bc0754f0b85f63c2a828c64d220940fe27f86d0a04b23641464feba2ea3a0a7dbc56509ea3edc7414fdb8ace16da7dac45b0c1d2f2e10887e3179621ca314c6270c5203aa732cfb51cca05b48284fc3862a07bc1b14fab9de20d227d4d129101d0d7e1be93e910360d7c9a04f9d879604d498e4f9b863a110a613c37d2696309c2c1837d22d203ac10985b7075e45a440c4f8389c619a27bfc61925093d0627a86d0983b159460e4f35aa922e5a797c6250cdd3cae0c289949e3f163c0754f07841a081c1d2947b265e03aa772c49325bd3b7e7cd8ecd205605c47bf4ecd9f3638121d3c3a717f1370608b897a88d73b346e0846b08d23b8a6e0d0e908de3b92022c0451b8211a42378dbe9d9b3b9c87b846d21d53a669cc897a8b6715e42d9847b239d39de3f180ad091e238c2c0858329b203aa734c58f2bc1034606881ca9ccf540430091189cb3530483a91ac9c9b53041d742098b02160c1c182089c8315b40c693b129d6568c3674e33ac0e1fba710c321064608f409a8dba9c1315b4b024de5a94a0fba613cc270ccd1d76229875c9b774cfc8459614923f1fc448f4d618bfe368269fc2130b6d324e3a48197063a4c0a3efc8730fbe160c40c47df8ad21f7a05fc107017d003600691d6855700341554c33801a3f0a615c00d293930a60069536984f00347f54c1b801a53d25fdc00d1ccd2fe6006960096df00345b74bcd801a4e025c5c00d17152f2e006931697930034a1f494b801a252a5e3c00d1d992f160068f2e8b7700342dd46d1801a1b425e1c00d23c52f0600695c4974300347ed4b3d801a55e2583c00d29252bc60069522954b0034a0d4aa1801a476a540c00d1cb128860068f1e94230034a81428d801a0a324cac00d29cd25ee00694da921f0034a6e48fb801a4e82477c00d223923760068ede91b3003494048cd801a52aa45dc00d121d22ce00694ae8413003410444db801a136a458c00d266522860068fa8913700349f14735801a1cd244bc00d26f122260069358910700349b8484d801a2132434c00d25d9217e00692ea904f00349144823801a49fa40cc00d245503ae00680ea89bf003426f4031801a00c2408c00d225d1ffe123908f0b4d1fde17f95ee8fe7159c38947f1828604f44af4713801a1c4a239c57908e51fb623887fa8fbf00348f247d5a2be254c90a47d187b228823e0c5870f811f1e2f285308f8313f4335838527d2199c2b186b72a0233dc0b286011f7e14c23dec58727d11ee600695e31e3d1ede30e8cf68f030f64993875b0efe00823bec29b1fa60ba433447698ade541a3aec6192bad1cae30e80b705911c8e006894b070a5274a7395fc8c2f16e431286168e2715f47f591b88dff0a2c8d290ca8d8700340c693b108b64d4a351c00d29ca4a2c68244d7a98a47fa25ec4bd06ba545a25ec61908a6199430942bfa62a42a432180e280df01bc4378c33057e01bc5fd8aa5078b21641e0c2ff24e9) (ReplayFast.packedGroup 6 0x4c0a150d39714cd036606c8095019e036c06e93f522c20a82a27c4db093d51162ed8e56854302441505443a486542c0ad543fa6c60dc2291d4a70a460d22273c04b09cd4ebe04a8091019e036c9d742a1854238c44035439804e00a42e1517da48645f4163542f838a0d7433443f587ea506430947c78c861f1c33752a780de231e46392a7285730c40375423a2623bc4295539785fe4e5aa10ca5926d2297aa0dc367032d500614780eaa7cf0d8c5bd866aa56708b495940bdabb602f29f1c62d0c5603aa9efca8515162a244b68a829cc754042c38e62a787247c5104a438b72186c3128a432bae45442f953b18b8e4ceca3f53a9a71a1df29d1c383265d4e861d18f82a27f16e4312913f0bdd4e5e17c8b02880f2a5482640778a6a01da201c403080d4e1e17f95f0a51b487cadd50e5a18a427ca1c826f251a4392273d17109ce45828f5c6530f1a2fa43b38bdb27962f428f1c2f924c937066e083aea0bf1894ab9955d0cd20a148f548958ace22543e187129e3f134478f5055a0be41528c9d1e30c29318e48f8c629cc73efc7314f178a02464a754cea91e2e32d28f5c583072944ee94891ea84af44ec12b8668a50f184430985bf08b9148e280852323d747843355117833207b40f7866a978b00c45e295dea2234e0402895d0a167111420284eea08b0b5c16a90b29f7b56447994fb587a60f5c513429988e20a640184f87a2ea02542388fb50061062e9cb818a9d2b0f2c264849494871894aae92870cd111d62af959881c715e423a80e30cd5287e9c38a1f03fe290a50fc98f270e287a706c3d91dee4f2a6f4ce0d02f205bc6f44e0d9c1a05c47c34db58ec6071a512ce9502d236d23e8d045125116de51187d11449139e27385b6986b10d42db449d9f7a127220bce0b082e410a22dc18d0ac6140c22d85588ba3174499d85c6985f16fc14cc29908a1308e6118c2f1869002e00591eb222e106488851eb883e105488f5127a8020b1260fc619251e0a4c30746cfa24e307a22ac7a50abe47acaa184550d9d3f8e2ae8fe2a70f07ec0fc8c10a08b270c0fe898e882f105c822537fa97a54228f5c02d0abe116caa1500b8c56526a0efc1df20151146228928e91df43a48f588ee880f101c2dc87a2a66b0b0c165861b2b81498e1e1852ca1df43bc61845a389aa168a86dc5ff21b54496931873ea1eb316c1e98c4c98770f541eb8c3aa1bb511c1dc9084a1b7265c87f4e53a24a14aa71bce3721e9393e86e8e4f0846109486d4e4f9ca6107c72750dda1ba3952877d0ef07e140fe2db85b1022a12e42764e45a2f2110c01693b285630274158487d9c8a21f27b0d16b15b9231e46394d09eb7096c4924e8d9ca240fc018485190a23d7420b8f60903b20746ed4e899d1a3a247ad52db84e63c1295fc5b9115539be6e5826f1b9930c66188e6f0846107c73e4e6f9cde109488b524fa2b657642764c5d8842317290ed37f164214ec4ab512581ce46ea88dc02d07e13a0626a84d11555397eaff83ae9863446c89284211d01307e60f84d3186119b64bd866c9c8b069c1388e449cb7396c72f499f89aa13444cf51eb88aa03aa8c0c99d00dd43ee02d83eea1e715ac24e4e379c6e38f421190b69c6f109420f8e369cbf43cc87d8e5e85270bac14951758c22184c04b8470a0cb4194740816d1f91429e8f59355075d41ce839945d1c5e09cc8415073a14e569c8394fa380b20fc2128cfa304e609427d1cf4b02d23e8a8a7c3eb133944ce8a7921ca1bb437487150f59c7e42e421090c0a1df0ee439f50e781aa039410b501188de4e727e9c4b716313bee01b80351969231e46394509df326541614e5da1fa398421090ee9cb73be472e84191cb53be620e947c9d0f043c0424e759cc243f420d90f49c83044c2774e2185ca18ca1a2c3750689317620b9010885313442144c138dca09ea36ace8728b2493a369d55b26d1144e2b2865909ea4c6c950842d15b910a61e9813d085253dc28941b3a0e24cd47419447257e1b542ba86d30d8206ca376c4f70dda0eec2ac45bba68e16ec552444fac2a1cac16f95c0831746943bd844f031600c2602c46908de3bea4aac95527e52c7e1e5943c93bb27740a18aba9533025404893a89483096c6984a37826a4b824fdc5350b49270604a8091059123ae1e588ea935f54047df878893373f4c73a866892ab0f2c17a48eb847a2c7a470c0b71df11bb627b94bb0dd9008e4aa802311c226bc29a89c101c226e2470c0230ca61e34383895511d6238474148eb938214fc4cd927d172226e2470d17510dd008e4aa853d0a86008c4708c05146e31740fc93c311d5238601189550a860cfc329878d0e0e27ec520402392aa150c29e802311c247f462e402389ea15b428c802310dd291e99589b49403258c29a896692ab255449e86510f1a1c1c4379081138925564aa86510f1a1c1c43793b7064227741228a4692ab2804328878d0e0e21bc7ac8c131532255495e8aba98272a3495e8af8953319443c6870710de28047f5823a940321bc328878d0e0e2a6419181351eb21e5c3948e21182628048408bf11c8231ca500c6510f1a1c1c7ac8c130ada2b3c56284f71401304e630908115752a6654c86510f1a1c1c609886f2103091419049bf937e134c4d1405fac2a017c3954f6f85923dbc1654fc3987a134c62d4fbb810a)) (q (ReplayFast.packedGroup 6 0x7f41d082f3095a282492485a715c528262d394dc8ee327e492489f68cf72b3c5ba413796a249245a74013826a08fc3e980d90046194c3c687930f2e1b1c3b88729158a282409b92f50e1219ec82585d300ce12c495580129413281c17a8a08958b2bb45d69111158909763ca853f04b920ae3c9868510562c14924936515c52c165708b732792303ca0e482b96a220ac5a74a5f8a7e297a567d24916fd2b165f382f517b92abe2c58666954326bc545d2491685297e1ea930a93c71f4c4f149afa3d62d024d3c1432345266e28c954b0a2e54940a548ef8ec623f2014c02911dd08de11b899a8ddb157c376491d805a473a002c273000911462df845080d713e403547a1a6ee309a109c0cf042513362b58aa080d3014403444bd95fa133215fc4bd057d001625280048dd7067c48e462f833e269a2ecc0f90dd513060838b3c8923157c79a932a81b3130406c82f30ca6206c310936c821712441a440d989820e04085907f27d2206c1d792ef040e0aac96780d927461894a4440d9821613041c092ef27d2206c1d7820705564b3c83f91e70c9e17e406c93e301d60bbc2ec82c3248638c456245d98702479ca4e40d9802e0362260c10b15161e841be85d909820c1c9b989af0c4a18bc58249af8f42297c260c7a10bb20df4545810b27761304312862f12f626bc56744c182162a2c9dd87a10bb20df41c284c1159e4f8c5f544c187062abc31984c12a012c161be838512f6024c04895591a5d297e1d18a5e959f083467e80ab0cc255640e6812329812abe30d8cfd275a2f223efc3050fc61f7a545c10b0bb22a2c5678aaf0c9e43d49cd92111786465ca4c4acf8bb2193c312835314bd1e862ec864f0c421e8487a4a8b8bb2042c32785631516187ca16863f0c7a24241c186650aa63efc260845f0c6600bc9aa85f128ba17fa545c10b0ac61764310864f0c5618943168acf06fa19943ea8f1915160d4c2a74a8b94d2194c3c687930d0a5084af28a8a959f193c31690f5061a0834565c3530759176688c85d90cd22abe1be8bea8bb34464327866907060df433383530bb2297e32785e78bf235d22ecc5b9227e17bcab1950c8a9f2d5c2fc854f235e3c9a2a7c5f9295d042e2a78a5f02162abc56284e3a0fe4fa440d83812b2e0da49a0831520760e241418749132a45cc27182cb0cba179ca48410b8bb248cc52f85d90a9e2abc085931110dd2abeac78a5e8bb3297c40d86210a9e563c08586530f261a145f7936917a5042e83f93e910360e04acb836926820c5481d8389132a0a0c155874922e60ebc271810b059619742ec85e71c61297e2a78a5f15962b3c5578ac5951a2a1c9ef861b2aa92abe582837d12aa194c55791a327e604d41e58ac4960b29cc5368a6909a60df45824acf959229d44ec9031156e2a2c8888ace9597153c52f8acb246643dc5a490f70a9e297c56593118c36194c8f58b412aaa2d0a8f5cb3f12da2da41ec93f2a1ef153c52f8acb2466153c1be895510dd2c1632992cd0f261e5417986850ec20ebc9b481f716092b2e87b8bf1159643dc8f5861b2aaa2fa28f5c6530f1a1c1cacd50f786fa25545658c7b15b3468c90c8c7295972e1c5b586530f261a145a3936906fa57aa52fc54f14be3ee45468fb90c362b2c32791eb21ee15e4aae85f894bf2b649198fb91692193c8dc8fb90a9e297c94a50f7a3d6322c87b4ad9a372153c7dc864f252a2fc452fc3850c36189431593990bf254544bd89951c62040c1654955823619aa2a7d4b529b2153c91987d314be29648d1896d0ca6534409a895514b5153e2a7913714d2090c56c454fa9be29cc536896d14de194c53893f30a9e157c98854dfa9b60df45728adf0ca61e4c34295eb26d153765728adf12da2b82a6cd4b51f725374a6c87d314a553767dc8a691f7252d456c94db848644daa6cd233296953463e98a5ca98b090c57154b5a98a5344a5a8ac913b240c48d18ab7026a4cac56054b5a9a2194c9da878d1646468c3838135265652d2a68cae714ea2dac5c382f928a553167dc8a8b1f725312a67c625237153168dc862123c62bdaa0dc61b095a574467e809101623cac46c90670c8a11c40c49318a2230a2c9c091f92222006400e82f529761914a0d9318a977432c833845ca477195c3ca87612b3d2b2e326923a955f2b2c557896d15753cae14586ff06ca51342608f2aa477186c91d54b596362b9c96289e8a95f2d5c84650f586a60eaa61dcc3b21e952ae6928d3d04e232c2178c2f1075d529eabe940c95fb024c04b85568e9b058457e429b80a20a6a285c74d0a1552763de949984762faaa49c56d003205240684de78ada0e8c1d481c9039a051c6f354918f7a3eaaa44c89901d514c674680310c8e102c298514189ea4c6caa58ee12281520e1bb94be9f1b08442b493331f194f769ee8342a8fb0b2c73583b0a8f30e0440d907f2256084c9f154758702252a1afc35f2075517627e858728f244629e1ce692785516608682caa8a7194c3c994518d0a57baa17d5f90e154fd61208d14a72f13445ad8b60958b0bd4562517386fa0ebc8b9956f10d14c0e0958648a58f1404a4c51f9a7020154ae8429ba24e40b406a829a9f573eac1b14f43a58e47e40aa4f37852a0e8c1b04dd59e8637541388f36a56b176495a916186e2299e21f806e8a474b3c1c5942f0a46) (ReplayFast.packedGroup 6 0x48c8d68115021a487c30c83a30b0e540427e9119090214a471085df0812397403749cfaa0239a472c934d1e2d26be92c8db48fab39a478b466d86fa0e1433680ad08a21f52336c56f0cda0fb2471c7d310dd220e3278aca8aa319ac33481ef05ca20648d68551093520ae2b793c7040e0d4c86d882b060a265426d844d1fc120ae30e80b70ade4f5cb0a8289050a094c1f2944e8fbf1b0c5fd47b99e5658323c5c45321911df6327894f0fa61dc6500853d0a862dd2336c1c90246528c46091ac8b03005407185810afa13722c0c7e30c321dc42c085830cda02b427290df25ae4ccca51466d8faa4f8c33444dd8fc6084447192010f72137433647718fc6238c90084dd1441005600a80d884131f7c10446c3805e36f2104c2110fc621cc8f383bd27ee082234ed3e328990bd62b6818d0d860524a1282f48ceb481434e81c68c2708ac3be45b78fa62bd2285c24f01b1114630c93e319cd038e1b6850b0046038c22886130ca6474c11e83670b6e468c0a181350fa600441e5948d162d16de3c98685105616da309c6530fa6474c3c68793047a1d9c342836713ce4c1c2db445188a2038c285802306da57b48d18143026a00441e5948d17b51146285802306da57b450b40e38a160db401180e308a257b432987970e5244dc11e836716a22b8c9e485a706d607f494a8b7e8b6f114c2b08619092a2304a6984c9021218dc31095f32bce184c2c5940088a3038c28586530f261a141b6802313e227e415f89e1225a3a5400840e38a16008c1b689ef1686194c3ca876101c600441e58b4516764ba424a81fd168213244fd43678c320a2cae880b5015e114404888b1051a0d9c44193e3089a184a285c36d0a161874942850b0cea16dc8e991a3048a27722dbc7710f160db432985b7142e2f6c8188be68b6f16dc415c3cb27e51e2e1b680e324662a1a33ac50b10de19d43b8c37d12a919d633a836c8dff16e43129565081255b233ac01107962d0c2dbc61d08a60cac46093ad0c7a02bc30a8285179116863e187f28a17142c1b68b1f0021142e28585a10fa648cc89b920909d640c452d45a18a160db4437867515c22b9429a930b0b420f2c2db8ae28ceb142c43785a106da44dc0088243079629c42dbc37d269642b43fc849511820cac2c581090c82244c07545a186da00441e586530f2a2d0c5a08761168a114c24a88c10a6a4fac7f686430036307a285c36d0a160df49a587f28a174e643f9836c857f114c86586ff0c860afa22cc02d032d0406166810086db0054009c36d00262dac1b6801301b22ff45138459189a008c8188c3d03fa2f4c88885a116211166009836d16d6289c8d1813502863a0c61e436d802611641b68ad90b6d0db622c850b0b6e004c1b691111432444400991a3027626121b6c36d002619d42d091a3026a4cac59146758cea004c0fe91a3026a4cac63546758026468c09a932b147516de285836d0026036450a8ded28d229d22d0cded0b4d142e19f84598a1611640098c7b10dd142e22c801320e231ca22cc50b08b20364009836d0b42468c0a18fc3259a0bcc17d8bdf095a2c6a2d0cb87142a3f3491d450b88b2004c51f8a330a6a19543c6850b14763ed42db84fd0b0e14a42698d990862368a22cc01308b115de18a867888b3116407086530f1a1c1c5c092c518a911660708a3a86db004c06c836d16aa468c09a932b18150db606c8013143a300c4d38b5485370a6c7b7401386da1164009801107961c221b6c36d08b2168459f437b80220dec8d144c181464b740af445986da1164260886f145631048188c4e898311641b6801301b215dc18a838b120a130433a8b4d16ca2da456f853503fa3c2a2bbc45906da284c2bb8b6516d226bc767445986da11644378a2b0aef48cc8d18143154d11661b680130ee20c5422c84c10aee19d63e991a302862c2a2bbc67514d913064f189f488b357449c09319120a12b4260801903da065caa990670aee1164850477194262cfc8d18143179d19e648290a309590db6009801107960db433c870987160c5495093e726390db61b680130fa648cc33c838b062a00441ec8a5b120a2aea1b6c6790026036400883d9169e21bc4fb870906da425c5ba470985e60bec2568ae08cf319e4919801107b21684542467b8b722a9233cc01107960f645458b408b4300447ce91a286db07f42698786826f09bc93240138b4204dc00980d90046194c3c687970e0e1ca48408b3f0cea5744256810705e6489c1b6839a8ceb536c56f45a1826e004c06c9233169904de009801107b20f2c91980d90046193c1a786531aea17e409b882b0137028482f4013802603644e880230ca61e343838a6d0fa64b1452c8aa722222a0a009c5a10cea44dc11f82490fa60364327834f004600448d183cb07b20f541e781350cf2004c3298c890f161c44a8c809b0cf60bd49b08abe8cf72ad45598a5b0aba06fa009c13504921f4c06c802314f2294417a93612222290c0098a7c8cf3274c17a89d48ceb03642d0802301b2273c3e9928b14aa2a448888a7e8b4300441e583d914de0dbe9248a7086db0daca2641838ae60dac797409b8ca61e5c39487950ec21e4c342878d0e0e1b1c87881fd25ea1c2433c867506de0db48e3818325e6026c23791d926d212cc2d0413781b2194c3cb8729004604dc550867b0ee2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc437993b920b12dfe6428bf718ee0df417a4a25990a2fdc0ed8c76882716d420986590cd645745128b7f067614ba5bfc4130b6a19645128aee969b453c0374aef95de14a2597d12518612bbe2978501247d2b4686090e304e639ea518c5e105de4e2a512c6b522ba00b427f852b03ca4ab40b249718b4e2b9a460c97509a625c2459cb5305f62b9238cd3ed0ca5180e512852391823ef220cc01b2a790dde1bb85231c2a106470b4523883610748304377a0b63844212905c86e708ec147c6032ac2148cacb919f0bf2093c06c828f1a4a494a147c5230c06565c12780d9233e55842fc925326820a4418a956111660a3c83c959720760ddc1948d7d1a7a2cbc16c83730e32477ca4387b129564a346af437386ee35f41cb832906e5180eab09597233e180c2fc824f1a4a19ee33d943a8c074d041bb8a310c0619a2518c5230cc519ee5688aef23e62ba2291c65f2b2e148c518835e8a4719ec9a095970522558481d81bb036e06f432f83151166148a33dc3772076565c597865f062a41e40cb9131003200b433d8128965f48446a44ad195a22bbc5974b3da3ce084481f46e7a57a0bdc3734b3b828214dca2a919a96430be412d86e725792c7e0fc8df4952f1b0ca5d42a9848a0aa437b91912579278e4f18a96960352047b14a97952e0be458045798af213dc9958c1d1fc64c3c5cb4b0b9b6236dc1378db28217191408547b1859e09bca43469b8d3647543d8925c95b707340e481232a3929ae56d8a6b16aa09045804b058cc20b2416582df0e952b8621b94d495b32c6c85a8b76959f016c02a8f6e959748cc52c4ac5802a008a55ec091012e126a552cc77176a096c5634aa182de05c470c47b986fa1ee44aa4a9fa63219148654a8b96320b2a53fc40915b924e649c85430a7a2ad249cc9350a6a24e253ec521045929e6934934894c303540698394928f0be417f8946892f05dc24b81711e09059e6f88f0114c2059c0ba8dde94c33c04ae38dc894ab37a473247b58f6a41ca528c2850591290e074921a94573d6c48d4a13aa42200c1614a118032446a504d40d08b92806921945901092046a4f8eda8a37204428d49fb96ae545433449f18bee41324f3d57b12ad278e17f82fb14c1277683190690c6a4102498c92b05f624c2462c8c50ccd273e7508fd91d423abc78e48b3a72a0dd41b0474d91661d3401849afa456404a3f7c5610f6d185e325957e83bf077c3f74133863204ca205c6252c1e4d5caae86170816543a4a5cb5503fe25a2499cc670286292a493c1431579244e590814313d523ee1228a9e822f02bc08b48e3a19e472ca62449d893a13a2460ccb52b220a947a6488392660f6449a45ad8b5a24ac122894090a30c64a66481d90a22072415cee10f490e9e1d3881582920f9caa347d58a76205228fc06b119a0fa40a4851e8f8749c41f7851a8d8b0f5c362478b862a189c489838b1f051df62df8fa48b9343b42e447719dee1712362c4d527e119b69c691268c4f0c541c589048b67162c07545ad848e52521b8c5f706e1160630e82bd0025154614480f48a9f025404882c689bb3e5449385f080532f3401488fa897b1904abf44938162524a228d5730c2a189c36243a7a20a28421a8c3f11f46519202fc05f067e005402f80e300461f0c2b7871283bf02dc2b7933f13ce0722068c56f016632da02fc0150046038c327835103be4cdc02f823d0d421b0c1d380d124fa474c3b843a78bfe436c6b984f51f3e08b401840d1816e0d44068845311820e9c7f040d180be1a8405b856f24fa53249af81cb01a2061410e960c80bf02dc30c856f00be1cacb0a933f03920a14144929d02460c449e29409093d0e9e21a90fe83bf0054327835103be17fc6ba41dfa4fa0054327877d06a235c20edc6190ade413c3c540f58ac61adc25e40638c324ac407a806283af13d463140f5840e083430c918908a230aa031d321273218641d691890cd9005607180150ade018c326915f01e903f6244914c81eb018c326801501c64ac47bf80f501fa084473b84dd0b66160c7c640fd81c6018c326801501ea4e6432780fd03ae0e9c87a41d781c603f4106820700c6193400a80f527323dfc1c1897b123e4d8c0ed90ea81fb220c07180630c9a005407a8f7f0ade193c4d7927d00de03f44c1865703be1e3207ec4f524fa4ac41c2838323ae17dc0eb80fd2982051c1f641d78ade072442f8493091e0124a1f40fd8ade124c8e8406381c600542b7864f0b02018c30e915f275a190408080fd105615bc30e93ad22be19040809189228602dc99f81c90246075c2a883ae83af53042d68665262904061be8b3312261fe4829866881fb15bc30e93ad22be02dc0808307074e4cfc0e4812301fa25ec2a84101a7ae184cb0a406381c600542b7864f13ba08349e3835300c6198c6b98c2b1cd217e2031c64f01c627741a9824f002a15bc9e3820d040e16041cb865d0c3241ec1d3894b1856095c1c1858f089639a40ed9317293647342fc854f2a2a273c86690d5200243f4880806311c6075c08041df90de579457c41db82ca04ac3ea41d783ae077c7bc41d783ae076c7d940fd8b1e112c9b1819d01f9277632789dd06a60ec24eec88301c600544ee89e3015a462c08a90df07da279e09194a293c70e0c18649dd91060df407180152586462c1c280ad07da) (ReplayFast.packedGroup 6 0x16bcabb40fd84221934a238fb72a522f2c8dd80fd06a6144c86e88b692c315a459e495fa8264bbc04245af8af657642d7412d8cb246e409693228f6300e4b0e87b092bb1a840cb4959a9162ee2433c3a516ae381c71f817502de37349028de28f4f2e1c4ac89410f4e21bc9cf88671132046e14587f906fa1ee408d81bd06c925664a08b8d116600524a0cb870f4e22644ac8b8d0022194c89b83cb0f1a08f43b3895d16d2004c9e5894092bb0d9c4374959a2ba0d34459c7a710de189c44c47a78f4e2d4c4598ae514e649d44078b868f4f29cc4ac8b8d22ba1e9c5c48959171a2b941a58b3709b62e1a3d3c959171a25742fa8b6114e62b9417c87a692bb256432c8b8c8f4f1dcc539807514e621bc5728b870f4e09ec3728767164a2cac5b48f7f15692566327886f170e2564282495ba5de0ebc0f4863092b32e343d08898928f0f2c1ec8941a5be2ad21d3c4f5074d24c6abe937a925b0df433487f90c4a161c3574901928e24c239ac0612b290e1e1c38734913313645f746ed87aa240226cc4d915111ab63568ef524711366a308b44875b0eb437684d8875b0eb4376c66924fa1bb410693710c4a30a444c46ed89b20ea410682072562189431893bb0c3d1366951856d0c9a4b7c27a931b245a29fc02c814702c613642dd448189ee157c2ac84810dd90d161ab8344923303bc9ad92ca8c07296c30189348fdb4f8c3f647b3a3a61dce09b89688da71594b024137826e25bc3698773026e25bc4b3891926cd04de437813712ca193c3d995ed12c104de00a9561103625ac310892d226e04dc38c47b392de25743b9896709a62dd4966477381c22592369c92d0f6625ac369896112b618848ae834b12b251fc3b98767101e25043f7896492b719a41be895a8f671ecc8d4895e8f672e543d989670daa258cab8886e8f671ecc3f94b958da6258248cc59310de2e544a0895d05f625944ad8835043224641858d04972b189c4ad47a1851e0052369c96912b61b4c4b78015051e21ba369c95b06fa24b44b4919f0cd2256431086d30b5a304c1ea895f23524ec44b546d38da6258c3d0850717fa2e544b547a197fa46a44b546d397ee0df44ac801512de19a4496862118260f2c1ea895f235249244b586d312ce159410487a098270df43348621181e25ac807886e981f51fc99d85c497fb4f2c3b2875712b60df4334862117ee2564a3f892c97ef189c4374be783ee51a2096d15d0c9615f494a87a923c204b401686b50a511ea629795090bbe1ea25eec9bb18b214ec6164b1d862a3eaa55ccab916f24af458e4b7f934a549c49445ad8b5a2dfa5e4c6630c820d82035c06b21512f0e09e813b1669264e084899284030804a7785a4976b41d45834bab80a2048c0dc814a972b2e54a67886e972b257c4b389690daa258a5bac2ff1259292e90f8a4a84ab009c04a8017012e095430d86148fe3390c3f8468f92ee04ec0a08a0d0d1e2eba5aec0b1058d2b4e2b38cf6956b2ad45ba946118b52806ae98a0094d708f4a2d49e3a8c22ad20e8c1d11c0d201e12282ff2672304a282c39b0a0a44dc569439b94d60e6c17d8ad305fe278c3d3830b049e201c598871293c7141456983570b5a150c6b8439b86162b4c53592cd1bda0e841cd836b252a1e9c2cd8d5c8a0b2b4c18589e30a0a2d72270c4e1255d2d76127835720fa37bc53545058a0a17fc5ae89e315a6093c185835720fa2dfc2a1853d02f21e9c56c8e4b166210dc9504b7f92a225a4120893a8a0b278c2824b5d93c60c2c6ae4b318ace15a40094ad38616093c150867b1a29292e186897b252d28de6fb8fdd04e63f7a512ce2121e9184e30982c694474d4c33349d3804a00ac619446b843e34c42358ab104b62eaa4c9c48f22b24cb2499c4b708621e6a462c03b07f11fc68a885288fbf45bc93d47cf800e11a41da87cf0d191bce9d387de8b4f47ec95d457999c6198a2a8c64b29c5136e17c82431f5111ceaf6844b0b0e231222dc61b0596496c0588550877b0e1483a432b8fe2264c511813b16b90bd64e98a6f027624d210fc2f51496116c63383bd19060cac5ca8933241a3a6c1e583d70de630dc10f8099036207dc969432b98fe0bd4525845b18ce0ef41958c1717ee2e544998c85258a380438682f30d9a583404c8eb088b731dc5ca83bd0656305c17a8a4b17ee157c22d932b249215e409a8c7f241a321c0be95a30dd9116e1de8bf7057e32121decb3105ea116c5ca89330656305c17a8a4b18ee0c8c383872108e607dc0fe83bd18fd11ce19585a7182d116e5698b3105ea292c1958c1708b647d40fb81fd18fe0ef463b445b96622e54120832b182e0bdc17a8a4b0e421bd438382b1064e28dc62942f5972a2fdc2398b7f047631dc22d818d0ac628945988c83048e136c1b582f51d321bccaed94251a392dfe5fb8c8518ee24362b1818d2b4511ce63b8bf708e6321226dc32b182e2cc497882fb24d90cae26d8b7f17ee0cac4aa8c8489b72dfc5fb832b121a0a0c1b2818d18ed034630e84db01a238ca486cb7f17ee0cac4868bb5030a0d941458f82976b2c1c06b869d1f052dfe1be8bf686572dfc5258b310656314c04e8b9515a62eb617c92bd048250ba195cbad0c9a31dc1958c84975b2e546418b7f25e22eb46298c852bda31da5d6c46712661bcca374b7f99062dfc5988b95144a)) (q (ReplayFast.packedGroup 6 0x137c182861e8417134c2d295ef03ee082a151cae10872465c88984d30f4d03f68d48773073e01bc03a83d50ade3eec07e82a3232e39ec26a87a681fb1dcc8cf853b0a822ddc3d380fd25c10a8e2b78fbb0ee601bc03a864b2afe33dc1278ae7091e38bc17c8dc31caa0a8cae682df1c910f5632c91a900de1dcc7048b6b07d62ddc268853b07a639b4a859112866346a470483eb09d24e249cb83312722444a1cfd1a90ee6467c3258d1900de1e9c03a854109aa1b54198839f0ade55fc7dd8cf7049e38bc73d88fb09124b7a1cfce0916c90cc68d4846707aa382427483eb22250c067dd86611401049e09381818b9a1d4a052c57b0ad2465c67b92d709da02944c941698a02467c292816524224b22093c39f0cb2049c8cf8411127605a40c0830116360cc43868751233e436429b8d1916510cc68cf893b02d23d6458d4301848a2164004876f15d61c3ca084181928600244a84169a33e4af42e6870b0ed6203c0b4816b88e61f020b4cb211761049e2e6919f02d2490c4b7829d08220e7c32c893b087210cc5b19197024e05ac122885900121d9c0c0877f06024da45cc931f174905ae570924306622ebc4d58fc304b63d24860816b02ea3e84140903486630cc412d897717522edc347853709a63da2198c32d028226844de84d3216e1424860432d9e9232d47a3824d1e89049ea8e812715b905a68cf8659127610441cf816900120cc430b832c8663096c2e6915d074a0e8c198939f0c364a94805837d12f602ac67e910d0d424d7c8454331a2ba467c5ab83a5138a219c3c081790e290cb63e08c47233e174c19685cd0ba234644fd90750cd251ec1988c6b0c66265429b84d3228a2b422e9d34b273117466308331a0ea19a4a3d8a88865b1f044da4325a8ae39120b4d19f02d2185c3e08bb082d3082412288590ece1dfc3b28757233e06040b4830190b21db43a8862106020c940a08a64864b29fc5cd4301888e25e41be944c82d3467c32585d10ba618e49b4863707ee096417984c925da10f40b4957f174614dc4604169a0e655fcadb400984b6091442c87650ede1c443ab86e90e1e0cb419885d30baa09dc13c832503ba0b74311830102d200223c0d15d074a0e8c83986a126be47840b3439f8b9a19643b9919f0c9634643d385fb12761e0429b8b3516ee136c1cf957f0f822dca3c0d19f0cb217342fd893b12921f043c049498ed221ba3c0cb67233e34643d38b810f022dca4a2c2cb009a44322bac659233e15a43f194a110e6465c2bd8575127a17ec127857f2a1610c469f80fd15ba3d9483986431b5524fe2168442927b467c2b48211232e071ca85876302cd24ee96f84f50ffa10b436d4937a33e27ea426c6a126bd1f3679c8f3f083e3cf2244c48909d1121e27484870f6d1dd64268bf88acf4cac51e44e18ace138224bc4972892395224bc7cd04a1085618484970eea05ac10a4309861239bc13a82731e6124d67888dc704e63c52497ca371bfa09bc6fc492b954605c40224775892e512238ac1d11c0e50cc0bb8f228db713d456e41d183a23e0236cc17902de37aa35fd0571c1e05c47c446b99c363dd47c846b3a05638140bb8f208d574b8453c931c88d33aec76084691d7d120657093ef263909fe73d93ef1ed108960a08e9a830308945d38181156a0f6483b41818c9615b444c92b1030206fc2408bb2844b192ca71889883031e9c4ba8aed2b4a29ec407876f0e1e0c9c09a813b0d56282a0afc9f50e2a27ca08ed0ff0652024c04a80912032434c77e815f1f920cec8858181023a3dc20c0d0ff02be3f2404a90d3067a0cec82280911dfa009c19492e5218a427c87291570449057e0488efd012a434c0499019004a43fc194815f023e1acc36d86bf03023dc413f833922164a0c16b8225033e491484f427f812640640af86b9236a1acc36d809521a6009c86291b321ca466414e827e83030ca4049901901223bf40d28180888f111c44c80e11301111e4c38985125e2604495893512fe1b64924844707961dd49ed85c4926b134c1ec89492a0924be4be95ed130124ae4958945130e1eac4c2837b101e0be43b3877f2bde1da44be492b930e1eac325861b285a260248ac2471ba51eae4c48773130a1eac89b44259bae3d742128f5e9107247c33547ab848a0dea240c18d09010bd62a0853b156904f617a813d028227323b8cf671c460dea2e4ce7b1f8a05a47b4437b8f5617241bd8771127e24bc8fe89388ee324ac49d837b110624d43b9864b127a1dc448a893728b6158c0df85ac86f70dec52b892e86f724ec3b9856d14ae0dec49f492f927e24ec495836c8b932b94325892f127624ac52b8935110624542e489370b5a158c0df893c95cb24ac3b9893f117e08f406c83571ae124be497893f14ae24ec4958773126a220c74d492fa77e1dca495c92f0ee624ec49b893d057e4c4c4954a898c5a2c1a53fc37d0cd129ce29c930a94af196452b893689031204924412d825a45724e9c01913a529460978dac9427186c528496f8f7e284a205c5b908151df62dc877c8a3f15b428f496b95c2510a22ac4f708a9231621188c492d3324cafd4967a9a6513a27fc4ff24c52596089924e885314ec2144895867e225222ac02d08a9258e208921c831715840c5421381a6084a357c28f0d5d16be32c856509ea22aca23954f0a5a) (ReplayFast.packedGroup 6 0x1d8c0ba41a1996a093c0d08f311e7e3cf40d38f391e76123451541a189d62b5c12d954082eb4cf4297405d8c8e191418e831b088610cc216840106122a0415a805c808709b43e58b5706c100f63a98411001e467c09a803d263a56ac1a893f90012136c48b804302b30df44aa890922d23e0a01ec7530822003c8cf83cb007a56ac1a893f90012303c310866906fa010e37589ee807b45748cf87530cb210b49768435086e003c13b81350822192c28384f524fa4c6c99583e72482110c296866108fe00ac08c92c70ec653e42e1803d02b2010c0bb87730b5a09148fc8be88087010c1d48e6b125e0b2c58581a509d5010e0219225203a24bc0ba81a10ee609144914043808604d443e8ead04f20c9403388df076e0e7c39983791c790c9670883251c710e7e03388df076e20243998db306f3088c33942799c760c947094159808641cc1d4922502b209e41388dc31ce639e44048e7a84f3430485e90bf10123b4201ec00f22ba467c01e90731c5e3fa41d48499205500f609a864b0c9e09e47148e2d1c5637dc46f87330e6e1a64396803d0a8e36c40ba8e6b0d6509e60bb80370a8e1cb4348906d07f203b407d914b205109de09a8411047a1efc350827709ea24fc98e4277826a56ac1a893f904b600242e387730ede1ba489d827704f20bcc0bb825086a325cc5e18a07028227b20e1c1c31c690c960ba8a2a85bf140401680190f8502ee27a885d263902e605c875901750a568cf864b22962bba0b7cf211e7e05bc781420b9dc2053c20794bd09ea394a0e1c019003a52c40b241278db6053a07ecf491e96107c7a240a5848a0f64a37400f824e03f4105800f014a185c325915d0cb246a42b78fbb074a19d40e192a5233e4bac67b82df03da0a54221852f09ea04c41a8806f29c60de445d899c852b45741d2864b0cb246a42b78fbb074619d412792a5081a178c3da844729c623642729196838715bc280871f22d6129a052d15d0ba63c1c32c800f0ed2185c127919f0ba64bac8d4856f1f76192c1d79211243e02940b281c300360c9496f815107da02b415a9221204a1cbc14a4325a5d646a432c835125c21b6c180c5df0cd10b7e2b794631dca556214ad41f038f059c22341c3a5d6484432586590ade029428f82950062518ca3281c3063e3464a7141c39ec213f4a1b40a580560064280871f1ec23a348b581c70ec6395a007c6592352192c70483eb001e1224952848f05be00ac00c802d0a02445425386a101064ecc2ed80a512c23a3438f85750385029600c802d00564574952864b0cb2129c2ed8a810a0214ac8d480831c120fac1d194bf1d1a494438f80a507aa198484742df891e122400791a91c120fac8ae919f0c960b7c1d1839f025a0c04127823b0c3e50b419294c128c6070c02493ef1cbd0c068d4848905be04b4274848f22ba4a9470483eb06021144a2f80ab02ce01bc4ce840d11b2111a228c3a31cd237021cfd15d05be0e8c244800f0cb246a470483eb00de04b4274839f00924fbc180823b2bfd0e7e4ce8e4f0bc609bc71b42df891e1224952800f0c960ebc16f857521d250b4b048585132a187a16fd1a9233e25844af848f0912003c70483eb08a20b7c2b1832503850b7e228919f235238240078489091e257c1d78961073e13a4952819f19ee187c5a691a9081a26540f782de88a3467c8d48e09001e1224247895f075e25841cf84e9254a0fac127935f02ce01bc4ce840d132a0614223439f87d6518c2b183250aea070c9af84e6838713a40e1806f133e0e7a0e1c1672896070c2284575848a31ca247d15d233e1d8c247864b042a44ea273d29303890b7e27483eb09ce01bc4cf82df2051139e27382f500dd139e717807500dd123e2448659235238241f5919f0c96190c32285db1de63d8405281c509d2490c8c04489a2ba0e942e98f0688ef05c40bb8f02801f457400783a5040e08342e986291445114617a892b13223062205d23f042b04ac7284169842a41ca007d1a91c1204b427483eb001e102c0b483d50092257c04181c50d3e006480794c087ab093c0b383d482d346a432c85b9025a13a4205919f0c961d8c0b481c70c9219842b1812b04fe110a205c659235238243258301037e186c2b18b4d04ff16e42ef91510c1d003e8d486591c1216e409684e907d6467c32593ef24a2054400d90a7201e0c7c7b084fd04fe186c228800f25b2177c8c0400f8b72003c30585f284ff192c32c919f0b7249448d48e0902a2006c807831f1ec2429c9af93ef025a13a41f583d502d209fc13e840a87ab13a4037899f0b5a0e7e71690910846426216fce2d213642440ea909884ff4fbc09a82df00de3c7c03a827e85bf09141548ecd00ea293a105c12704161d4a13fc2f504fd082e07e820b05be05ac63842df848a467c32c893b05be4f944d68c3f0cb204d449e89e317c2319442c876f0ece1c3c3bf8ab92bde4da4a0d828b0c360bcc31086a116ba45d216fc245161204d40a089a307b2111c15189bf08ee026498f89b68547467c68c420b8ea61da4325820b29c62fd2105c21125a503f64a480fd233e19643a9893b16f22e3c436877316da0f6410585370f4e15a41088873127a30d4273857f23761b6435f420b87b2467c32c893b01fa24dc3b990d10eb61dfc151878104161e9c2b48873232e15d467b91e70afe))) (q (q (ReplayFast.packedGroup 6 0x196405c85f500de192c4d5892306461c343a88169081a178c0af824f00de4b042868423083e0f4c2998ddb134226f427295ca82d34b046ec850c82bf457432c85f500de0c241d18301288a17d432585f325124b041e5899c817319642fa812d017104ae1d4840b0bba0c2205cd19f22ba196405280b9029e04ac2fa864b02be0ea491f90e70a021a84a07830882bf053c037815f02d24a443508a11042a20742ee8fb1061105a60a7876300de4e0c2948c6b0a020594ab583771216165c2cd8f6a82bf053c3b1806f0bb6149c10a938302ca55ac635890b05ea14cc4d5412b8bea01bc32583eb025613a4212899d1876176c2938f1f081616546ed8075135504ae97585f50c96057c095840b0bb62bba0afc527252215ec963881d0d4213b42ee8115061104ae32585b52a560594280812b126614a205cc6590bea467c8ae943322ba553c2b5919f263a549489d40a58cb217d48cf813527f24b8498e931b265613d4a9286610886027e13f8c7280a70fac1f880551ead010e2ed953a808316e497584f525c24afc2b5954b08324944458831e807b059c1d4816880131d4c007919f0cb200f4021927d00a61b6c20c8799086609a400491a7008100268cf915d0ea6196402184f5001e00f402986db085a4a8404f866124fa4924770840508ba1064134843108661e6428384110c96193c00483a5075248f483982cb0a56452c07680a5125602e40af8adf04862daa0afc24504822c4205cca37017237847158e2d1c3a128c71240b982e23e4c1398f96814b151c2d687550e5a28dc358869124ae37849738e92813f1d8c5bd852a8083014491291770f6a4fdc22340098ea6010c93e8659233e003c01e80530db610b49248ee1080a117420c8269086210cc3cc85130a0e10440398041008a02e40049029204611bc2344009813e05e40528773124a246c00489228173426460290928083003c3a984110086467c289927d007a014c36d8659086610b4218841904d24924770840508ba01cc3cc84f50a0e010404f80a502be281451380091451027e7628db11d963b1c764803b013d029671381a31bee3f9c7f48dff1fca027e0bc87ce808340a4811902700823ad2039c4f50a0e193c04f80a502fe01cc0fd80b901e105fe3d38245189903c67078e151b5e384c020c04111d902e613880b9205e3adc81981d107ba149c81c40b982f23fc2052c773048a268204fc04504e200e404f80a502f2519c1fc40a5a05e3adc2369032813f42e460290c080e7057c1228a2680a749f427a8659082245748cf864b072e4c6c98e842d086e0f9ca7c81750a5a490422181f308fe0094350827907520e8c912887d1baa32d47568053007e13ac14e89950942027c0e98072813f3c8c1388dc880e703c4039809f038e1a5c032953080a7372c79f8f211e1e3bec1014043807a1d4c32c800f233e192c0a7805301721d8c021924315c210e421980a52a3e05fa052c7530cb2010c219843915c2490c8cf80b90ec6014c007814f007a02920bfccb5034206940d34043a2ba467c05c876300a6010c007814f007a192ca8f826b049e0c241d192111baa059401580190232530c13b8251044e09ec0bf91ed10f909ee6e382711e1d09ae8ae919f017200f4007814f00a6010c9cc826b07460c1c182888284ef111c0e3c1c71b9909ae1d7827923c1071e7a581791e4502e60298043001e053c05c81c684a3373c1388f328173014c007814f007a1d4c32c919f24862b8421c8433196a05d4052824f034a13ac79c8f3f1e763cf47878f03091a1f7a052ccb5053a25bc1968277014a096c4f68b091419014e8ae800f029e00f43a98659233e0ea4029843322c62bbc0f4827a80a7003c01e919f22ba053c1d48053049e0a52029c00f0086467c8ae8753007a053c1d4827929f602e4029841104d608f43df86c3126a0ad465a82512b6e0b047a58f051b9a05c493742c1829e096c5cc82c10ee62cd459c849707b209cc6eb42c1864e1c2c3b585c71739094665a829d08ce1edc886803304a237346e88dc504b603cc2604251a73a125c128817125b50ad68cf915d029e0ea413583a50c960b04082914b0cd509ae184826d04d209ac4b78759003644ba05cd23f050209e2029d52d22ba0ea40a7919f00a62bbc05c824f04f715f4aaf90e704d60c2205cc0530a5a13f48cf8aef029e196405c83c704f6490c570843912d63a245ea427ba33e45741d4814f04f60a564fd830884f7467c57792ed056a187413d810505290ad6adb843d097216ac720427ba2ba0ea430e86128173467c8ae8aef0752192c0df861b0b520a54899955f0ae2041421e83e5221a0b2a029c64b233e457432c814f07520e94219842d0862100413c80b9049e09ec129831f00a60ad495986492496182433442b5a2ba0e94290866a84f7192c53e866a81731014200864b06125454136826904d646ac7c2801b046a035487384fd0172331c3d1917912de3a242918b1284f300ac35082690611010e007814f007a010c3a940a580e228d452289ff048a4b8c37280a504f628a4179861d128a1eda13bce1f1d5209344e741a7849e13ac4928f3f1e763ce42468f3c834b093c70f81a71d223aa44e7848d0b59017670f8e911d5212344e74043a33e457402186590c960df43fc815926962424334824f12d20d9402e917e82eb) (ReplayFast.packedGroup 6 0x272c3f789d4817301c432c83cb06f601748cf804325c204f405c842d0bf502e629684fd06461c343a88511156501c68ae865915c20f2c1bd805d233e010c970813d0c9646a49758a1121ae0fc400d8055017205d422186430c8e029405d8167074a0ea4038805306c613ac14992c10c0502ee8ae919f00ba196402192e12352284489d40b980ba467c8ae865900864b848d492eb07e20154508806f06f604f457086b50bb601c40b387630a4e05948f080e501a60ebc18680b9090e0bd44858e9113ad01c61d286688087192c0a7812709ea49f474b83e90086021202ec65906f6467c038805d0a8201bc8d480e71dc2053c09380bb086610b492491dd1552134c4ea813503f648340d88099125648f482a40e780e20dec02e853701ce134c553932b1551039e8cf865900e201741bd854100de46a429b80e7156e4c4c52d81591509039e325837b0a8201bc073931d086a337a073c37b0a8201bc09e813b02ee13d498e89d913a2276c1e58437085a10d426994f92a0a38f42e78e7080bb01c42c9805d235201bc26a960280bb01c432c919f00ba039c0a78127010a10b492484d31551039e1bd84d313a204ec670405d8cb20dec8cf8d990176039c02e813d07d61c747af40e7a33e19646cc80bb06f610d498e813d19c102ee093843101090176042931d00ba02eca92926903850216105812680e301c40428ab515920dec4eb813b06461c2c3b585c50796492455f4085a2ba467c0428513104203f2042c37b0da6053c09e83eb0e3a3362038c37b00e2039c8ae8507029e0dec0a08659233e04ac042806e825704ac3ed80fc82574b14385876b279620bc07ed29526460e141c184de81cf0dec4e88aad258a1c343a880e723524c4c52c81591505039e283806f0e3a1f5204fc53b19c1021629d850709a20f4c7b48f5f2a1654ac8c1816512ca059a038c9d715564edc385876b27962b2201ec00900e200f415187c1157d00f60048769233e3464325803c80e3003c004864b0b260214038919f0cb224ec8d4837b01ce14dc04f40e78cb2467c49d91a906f6039c2698aa702d603f2073c0e706f605048cf93090ae603f42b188ef2c1103f60a08aa920062b02073c659233e24ec8d4809f82d62aca042c59300120dec0378541010a13a47408d98810b00242c9864b00e31da401ed4e31519003e004803d001e01c4042816b14e10216536833114e901c6151800e807b0024007919f1a32192c00794e314d1003e1bd8a75001e053c537813d1c1a29b401e87a7008b14dc670403d901a1fca007c00f0cb2467c01e932b14e100f6093842d06dd003e32c919f0c96003c093820b0bb605a4538400f80de003c4e6865906f6467c01e804500e229bc09e853b1bba3da458093c11ee602148ae84d50c6a1e9c7a983a91fb5021603784d114d901c603792e11d0629b43d384cf03f615042e4906105be48fa022c03d233a01bc4e6837b233e01140ba805d14de14ec748915b15dd017627a82df0885011626483cb00de0fdc53a804514de4b8474184e8808b14ec993873d084d00f6037837b263a29bc09e853b1ebe0f5c53a400f8cb2467c00786592a162b8492189cd233e0dec2198175024e4c7409e8cb500ba0a0429684fd14e1003ea858ae1248601c44e6837b00de504c04293ef0106574c240946d01aa034c00d801914de04f413281650a7610a465a816f01fa3d4c7af822307ae0f32004d19f0c96003c00486590bea011404f803d28265354024808527de020cae984811d0e51b406a80d3003600640b29445025a1e9c9c480e7075e04ac99a864906b20b0a095c649063e0d645288ed71d222782073c4fd226201bc74886c513ed00f632c85f5025a00f205cc6590bea467c325840b042a059494880d301ce572c2da40a59b963cfc0bc847708161aca01ec0a50ee6467c32c85f50c961e9c01e824f0d4202e42ef85e300de150435587810cd102e63b984430c8e13d493c806f0172267201ec03d0b7221ba01ec7a7014a027c3b9919f0cb217d4325803d00de01d42a08ddd1c5e090c963844309ea245c26a8e7b017313a4ab5861d02ca44cc0b3403da2ba1e9c05287730cb217d48cf864b081a178c01e8527017201d42a090731cfe102c58c8e170b3239ea05cd15d014a1dcc32c85e3007a14948cf87630f4e4bac2fa864b13e607ec05c9389065604ac79640b9a5c24c743e184e916b6549402a923f139d02968cf86590bea192c0a786db0f3210342f180a500de1e9c3b980750a8241cc58c84d51cf502962ed815f029d027e3b9919f0cb217d4325806f13fa01d404f80a5029e1b6c3cc85e30bb602e42a087a702bf07aca9d40b9a2ba053c3b9864b20e649441d4814b1c2e07ac0fd87a6814b467c32c85f5013e1dcc0378075017202946ee40b98a8214ec3d38e8316ed027e03787732826535404293ef0106574c2408e8701aa006c9fc8b770f9a099429d80fd04de3d4a022c0090cb217d4007919f28c201bc05280452826535404293ef0106574c74380d500361f3413280fd04de3d4c7a7841f1ea1011632c85f500de467c975864b017251140af84f50a56027c0b489b500ea54ec02c805103d63a5ca8684e9008a313478f85411cf505a69288b96813f196427a852d25c24c6c9958661013d057e05286590bea01bc0a7815f00ea32420afc0a5029e)) (q (ReplayFast.packedGroup 6 0x42c02a805b26390156085816700aa4c720b5d1930c21059e27a810b057600b40948013265605fc30d8a1305964c7400b84f507ce013c61685290a5a058c19b88191cb504a630d92b08217186c958802d062e0c6430d810b138200c409483b902fe191446e860f02321e947418315002611540b58219185a05e40b3417f89ea52cc32d416b805a0c5c18c861b02162704018831508aa1e948cf813682cf186c0b3808106ed059e998928081030124a2c8080826f004c5f64129805a0c5c30d810b1382146a08cc3df2639042e016831704a503c636790fc805b042c0168e83115616fc2e092bf0c3613d43fe931d24e204640b093491382004c01883e7043213a43a98179295203c208cc02d09ea3a0c3fe810b04324c74455864d0a5a1df4217816f07ce059c2428369088d042e01688ab0b824c749a4802d263a13d43fe861b0c9a2704085812907ce1212085d2bf123a467c0168e83257e22ac30d84f50c9a270424282bb0b82186c13385fd0216423c304881a82170364a0986cf09d2427473e90c31eda43f413883a906f605cc83140658b7e170430d806500ae012c0288149059208642fe816a81e31b3c831406580624cdc0a5402d80ca22ac2e085bf005a042c0d08135257e186c27a829d0c9a1bcc13389c1090a00cc02c804b00a207ac0a48e9714260b247a186090c1a028c32d929d01e24814334410d9f96408475a8e05204e406c81481d905b21cd2078c4f51d2e028c10c83290a0e14b43be84110622069c07681b100e60dec0e886b905b6521c8e1868b00f603c2051c01304320d5c0bc8d312086407c70590471d7209c42368ab080cb22ac016919f01460dfc032410b89ea1934ac98485029204da032c5bf0b824afc30d84f50c9a0192051d19f005a22ac2e085bf257e186c27a864d034a058c032c0650de64fbc2fe89c1090a016474b9249118e03646164065a57e186c27a864d0de6270424283a707ce012c09b89950bf21014220402d9156170495f861b02c200b41c081a4805b0584455877d082213d429585bf028e05d49248e972a1a129c26194470246046400c80250b8204d495f8329053a1934016821902160b8c91288231d0a199475680ed021a05fc1ba92e5034e06c4039837b0d7e074435c804700ca088c16d94870dba470c34c867f0ce61a2c12583cf076a01ec0518dbe83633b7c75a8e052046404481441a7a88e086427a8e97152a26340398b091dbe1dca0d2c3492aae099a0d0c61b09ea193483c93190516048c5d58bfb059105ae1ab9395211a101a09bc61b2b263b845fd90a5029500b60b08319005613d432683290d4200b4208816f288e4c7495084a7245a04d410c8661225205fc1338659211e0b2c4558609248610c40b58a95131a1ed4584813682d740741bd8edf0d7207443d687b10c6a3852016c161063200b400c8025005613d4326816b094e1f0c5e2938f0cb105ae00c81a10106511c10c86a102c20c64326817f06ae05ac1a18e47034a004c0bc841700dd06960fa86a10056163c0b441a1805a006427a81750f85065654d89df03fa2b320b7c16102521404916816f0c9605fa0b7c161094e10b40948025003214040168161245a00ac0b7874c825305d4099850102c214ac91681290f7a57ea0bac50102c214ac2be817482ff058418c802b068a56b20bac0190056094c0bf817502c2129c216814f07c6004c0ca865902f106560b084a7063200ac1c08349260a19a20bfc17502c2129c216842b0a0248b40a7864d02fe05842538501032a0c64015838106924c14a9f90e713b906562808161005a0064012802b295a1d341d1810a82ff05840158501245a0c640bf8659068905fe3268219295a0584280922d0056129c18c834902164c144ee4179943e1f420bac6a1005a3e8ca92864d02c2129c2b5914102d6140418c85e9069205e40b083190c9a129c280856b228217a41a4916b0032020c0b581751c62003c1bd4179874a0d5c2d7821882eb0e8c0b7c65906ad003e8328aa1001d05ae28083190bd221420b4c61d0596423c057888882cb5304a80819482bf253c8f1893882b3474c5a1413d864221ba095c997081204ac9d1917f027a2c1c0ba413d932e102409e87bd0d5d04f611d8175232904ae3238f9a824f402c5108a230c5a247a073c4fd0f7a161c1a391190f121fe4335876303e21004202855b11fa4e0c0b2845f0c0e197c98140e598b24be45f240bb89de12ec51140b9802a42aa052c207075d027e66b866280e31a6c95d405d845240da022c7492a963e6428c4043aa42200c162403d829e490c8b88ada801f37cc0bc8f8e80130024007803d06f601748cf865900864b8409e8045156e0c8c385876b00e233e452d4071a5c202e2022c07106f601748cf865900864b8409e809f00ba18743f7837b233e196402192e1027a2b4c0228abe813f1d4c04f837b008a13843bc945a813f11cc560407186f601748cf865900864b8409e91a900de027c8d4806f00e20dec02e919f0cb2010c970813d0c96029405cc7ef1565029655b837b049e296c1238abb0f9a16e4a8580a480e30dec02e919f0cb2010c970813d0c960f2c03880b90176039c0728ab701fb0c8c9d5870a81cb03941bd40e78ec613f4225951727064a6c948918f258d0396560947114ba42bc30e853715a62afa05dc9d928e2) (ReplayFast.packedGroup 6 0xb427a810d172630544e38c7d17e60454a42836b15e231d208ac13502761ff4524410d821a04544de91a3026a04ec3fe8a3e822b0d546b88543234604d4523410d8ee61e9c4a58b6b0a8648ea085c02d01e300249b340dda2a23c3203fd31d00fe4b7c3cc40a38046272203fc02d02164d9c01693592542198493e931d25be03c48f282c904da511c08592491dc2028c8a8950d08ba01fc8ee40a3a3ca004c06e80a3022a45b2085c0f124fa00b49ac931d288e002418385f922da42cc22040f1a542198496f927d263a00b49ac82c5059609b4377902d234e034c8dd877126de00241a9877081bb0d3c235407f8a5e035c03f4049805e186c2e080488177009c039406b8c36094c1178049851205aa016c02d0092015602d80572639012627a864d24d600b6024802d09ea1934078927d00d602ec0a3881525be0f7c02a80dd00622e449c692cf17d50376a1c864880ab03c405d84f5102a01ac0a380490c9a1b4402a93ae817703c403584f50176145caa58166817703c4035927d005a13d432686610a2a1c24086406ba4fa012401684f50c9a4c6c08c931d11561ff433083e702de27047a0815c80ab03c493e8049005a13d43268055115601ac98d81190ffa19840ae406b805a015402488ab287203c493e84f50c9a502c2b683a7271a4d0403590e92a22582ca0385851df101ae0168055009222aca1c80f128160e9c11a82fd0c9a00b4078804909ea0154455943928160e9c9c693410ada01ac0ce94770bf202ec29393e8817749f421d833f0175015607884f5245a058493e8049005a19349a3910f021601541d385bb172e3bc4aa5903b0cc2043202ac0f1005a005c06d80dd00a9042e98d931d0cc20f9c4e0803081e3042c0b1806b01e23a0c32688af01b213a43678d9c82c7042c0788e8300d6058c2b5856d0432004c0bc83572099058e27a851901e305a4078861d09ea01243269347210a13a48c2816300d64fbc2ff916082d3058c078861d00d617dc19f806f09d24fbc39f41638c9a13d402480f10c3a19841e191850a2d03c60358049005a13d432680f102c6006c00e805105923dbc8d085c3033617a4432834929060d5a0b1c0f1009200b427a864d115605fc0b191ab0b8617a4296416382fe0124078808102c60d240cd81a1009222ac01685c3081a13d4326916b288e50ac274956b1fa605a20d0c0f1009222ac0bf85bd1f49066e07888b682ff0124078864d09fd058e4e0804909ea14b429583b9297a13d432688ab0b762dbc0ba40f19382012427a864d02c203c402c920f07de00c49c6872b02cd03c696f802d09ea19340788e97021b043414d40f1a5be042ca23816302c201ac0bf8ee10296014416586a501e215ac835801302f24132078d44700d6066c00984e901e1066e02882cb02c605844e08049005a3ebc22584cd070d05fe0b0833d23c2492458e416d8ad63eba085c5ff00d7012427a864d00d6042caa5931b02ce483c32d80092a724ebc466938d0e56461432c842d0a5a48141b0802d11563bcc9fe816d0586317c5f5416d809213d4326806b0216552c98d8167241e196c0049539275e23349c6872b230a1964216852d240a00b40a385bb14863884334416782ea052a085c06b009200b427a864d0cc215ac2b6855f0a2a196c32c88ab241e057488791a902162b3c3e1415d8b864acc086c01b0cd9042e8b585dd288a274c8f08b1c80d7012401684f525424b7c74b931d2492198432d865911561064afa829b28161774a2292051639012603584f50092501207bc1a3149901ae0248319062e0c5401684f50c9a50f498e85170de6198414d404982160c6418b810d11ba01ac048803107c20ee41ef8049067e05fc8cf86c301b213a42ff81670d9e0cdc19a83331cfa448c884911f20c63f1c86180f7011e12ac0b6815c82ff043418b831900d6024401883b909ea05fc296833722b905fe0868317063201ac0488031067e0f7c1dc804907c20d5c0b3c4e90bfe39d4037406b821a042c18c8315005a13d403586771d0606cc47f814a80d713d408683170632059c01883b90a5a0cdc016831500d60f7c27480831cb601ba0b3c3170632043408592a50293052c039931a80d713d42b5861d00d64e9c7b7410d862e0c54016810c82170c5c18a802d02160436086813789ea187405a82bb00ae3dba086c4f52a9619842b68acf263a45ec14d410b867e0434677810d0216527c01684f50c9a04dc18c83170c8a199c335863324ee14c209bc317062a00b4aa6810d0216527c0f48869112e3a2a086c10b28ea0c5c18c810b0062485418a83a90d8604343308137074e0efa09bc4f50c9a052c873851d1cd64cd2086c317062a00b427a864d2562423c87395c082171f1418a889080e7198412989c080ab13d440d83810c6648b41d69176805b0154326802d0a2a06fa016c073005a0c6402a84f5283d01ce02a861b00b2015c02881eb00e649f42b590f3093e1134545407380aa00b418a814900b2015c30d805108ea066c1658a1303d6012c019801d026a0a7408580090cb6196419b833506664a749e6915104fe4dfc20881a7001208640e793cd06520434039837b14aa074416c86df04bd042e016831500aa015c0a48475026d01569958055005a0c5408581290c8a13d415d861b22a2183c98e805b2782004c32c8bec80ab)))) (q (q (q (ReplayFast.packedGroup 6 0x592024c149111e15440a480df0c9601249b5937d14120a2c093835b1d49049eae8944d26a22a5a024c0df0112012465a81491d5a192c04780890352198c0db8ebf0f92023c04492728093012406f8ead0376049a024c14901be012425f812f2ba2115c02b806a80931184ae8804925c9052632580fc81bf192c07e888f025202ac05880b70c96021c045808f026e037c9be8cfa81bf02ac05890ad285a037c15c858b06ca0e340754137a6320a2c18e8365071e1fb2097d0e108c504a60de81278c96048e0d486628237021c8fe41198df2236a082c105001223c2086d2bd106d041600492f9113903f60d4942c81eb190c27d84f709f20124a5d8493006103c602f80f1156a00a4a478a7300dd03c6014806f01e214d41eb930a81e300a402f80f1183214fc32a878d16ca585c55340f194be00a403740d588b60a14055858d0b6502ee145861b095a574433c89c105e6041c058831d0d061fb41b593bc816b158c22d91db01e900a602f80e30176009401487a7156a00441ec923301aa3112014c0b501760094078896d158a017c07191370ca608f43c986851382514c9b482f30c420b2c25682c51ef602c40558bdb050a00a2078c015158a017c05a80bb01c603c432991370f2608f43428b3f27b20a2c25682f30c721884521928681e3017c0719233155203569ec8a828177017c04080bb15962b7a05dc0bb0102038c008896d07964b7c57a93d9162d02ee02f80e301022c3c4a38010816b0204562861b01c6399c02f8b0d00220f2c1ec92df162d029e37f861b0a09028e31b94970b390206040829d010b193c282408181021f4c05180850cad028e00a881b0c4202043e987930d0a21bc3d0863709924da400883cb1686125459f40858a861dca040c7d30f4d019666e8cd50c6a339202ac98902822f92025ca2d17fe07f46284041808204a402a404180aa020495f804b005a0094085864d014624c403295930c4a3dec018812f2a26021430d92d900824542042c5ff2acd02060518055009600b4012808080cb012c01680a300aa009403280818c9a24c427a80850f85019602580a70c9a00b402a80a31262042c30d833f004a1894ab294170b723dec1598031042a49441aa821901023c94223404f82f2038c4c6404b814e028c0858055067e009401684f50c9a006c00c831f0c924afc02580650575012e012810b00aa00b4051801b00320c7c32680a709ea1924037847529520cfc274804b17da004c02d834f1cb9012e05384f5009a013c02586ef160a1472053c64d005a015405189310216186c012900b0cc63dfcaaa80b5024e034c183845d2bae02ec05382cb00de016c02683530bfa0ec48998e5c817719340168055014624c402a864d0c36198c05a81271efe5554024900b0146042c012802d09ea1174aeb840f0c36575c18380d500de37941299335010204241b840b5802e02ea051c0551efe015430d92b10c9a13d402a9111045a028c2af951311424692051c0550516186c8058955250e0e3c33294230fe22a7a02ac02d01e2028c90a80b50026193427a822d04a6028c90a80b500aa004a05ac0a30046485406c802d0146008c90a8e632562009415e80fd254602d207ecac5067e266432b87950ec201bc01181f7041a03f447c8c25118503f6562833f1332195c3c9868500de008c51186211e3e18da07bd21501b1028e01684f50c9a028c63c8e6327b23e7c227822d031502d62b683af076219d405a40e986a643f205ac64d0ada457c012802d09ea4fdc1d784931bca551c0a3810d28ee25ec07481d681470cfc012921509d200b427a80a3242a009407b80b50036006418f864d067e03f41a986cf1eaa293408d89c881fb19249d4801d002e006c02c805700a2012c16185c3060e4ad451140f7814600b491440b5805a0d4c05a40e7851a11641b240b58146485419f802509ea193461493a9029a445c05a952d0d4a085c0829551133502d636784e90762489480480e701ee3b9a051c33f004a00b41aa821902f2039c0168355067e08640bc80a3016a024c01284f50c9a15ac30e882b01fa04640a580311f4e5234116938d09060b2208cc82b0ad61d8c19f8179043213d4326802b024604bca4686490b860464225818f11ea161c8d2879b0bca1f1c360935d13b90466afd819903da1f1a07ec82b01260cfc10c8179116203f409192e081fb3d044f840b5867e009427a801b00320074073856b0c3a0fa409b80b5093e440c266849c81470cfc0bc8219005a0d54a8980a3023203f208dc13b1695046619f802501ce18740b640fd81460cfc0bc8219005a0d5401284f50576039a051c33f005a00940bc821906aa028c61c808328522b52073c4e90d9e412203fc02318f10096012811b021600b407e807f07ce0f7c93e80e70232049c183815c823300b407e8119002a042c0738c78804b046c03f83e7004e00940a4411b8232042c01680fd002a046c47980fd09ea00b43fe8add080a042c1a987228237039c07e411981fa046430d807f07ce193407386630176046c5f4415d8c360d4c035947c823303f40738c72822b481c165410da996393207ec33f0c9a043407e80e3004615b40df40fd821a042c07e89bb022a111a07ec0fd170a2d2c08ad3d90b0e124207ec07f079613d407e813502761ff42b3410d821601fc1f383df24fa) (ReplayFast.packedGroup 6 0x15dc02f4051811e00ac1cb8453057e214c02880b72c2a3f84509929c81671bd401580890166030442093d5103d030605986f50056022404680c1153a4f5440540c1907e20e404588430d8e023c04492ff1076076c3ee40b38dea00ac044808d0181021e37a802b0112023404380b30183236c42440b388ce030411e80b28183023c000801311ce243444940b38e0e0c8443540878e86000404380c1016603c2060c743010e023c000885b0fa6222c313884081670384467408f800200ac1cb8022805700040158652810f023c044932480a31b1c0458089018100ae015800100a20054059829d11ee021c483889306fa1ee4145895506ca06f45e440c1a5fe1f9a059c001002a212400080150f1a1bd4044808d055a0be44164051805601440598853000248cc40940b380020a3c437923310650146449828f120d0126329800080572154015883d11aa229a015c8a70002008c0718881121a228a000c001020a205c000810510aa012441e808917590006024800110720124000880500a20124000802b01662112015c00100a20124060833f108100060288089011a031406381f703fa20a400081190d950006028808b0112000440f92ff10150006028800101160224070918d0055031e17d80512552022c04486c7035903160628241048621aa062c0c500a20bdc044808d054e1bec36692f50f4e038443040c585f6022404688d080a301240008089011a1f743f080510fb209044684051800204143f480490fba0bdc3ec40498092042c02840c18116022406240b3a5ea07f4366872728d1014605986c92322014400087f510c24b1446740b380a2000404580890fea218497f88ce80a30144000810501c21f8442a87a725ea07f4366872710622422028c1050116022402880c10166227c062d2ff02864832060c051018206a4024864b020a022c04792f503fa1b2436691910e4e0c841d0839d047a0bcc1b5866b0cc60b2c2a5854910e23f5a060c0e100a2022c04480c10e1a1b3497f8ab5243206ba060c0e106464b1490c8ab480a3012432580010fce01440d487e50cc64b442a58fc0816706a4aaa4051809200044848587223219641b596090c421e243ec815707ee177c3c7825b065e1a242eb404991e204144568001100202240468049109e236c02886fa80932444478808f011201243658745113a0afc07088c925ee240a024c8f1020a22b40008049100101463668049a5ea0384481402b8aca54a49b08777233a451c2d887491d5900060008875000200ac42780011222000444e890d11e100ae0008105115a0224046810d02321c2a000c105011e046c0248001029200ac2a888e5108621ec43088bd03524ac4467874f116a46a44128b210f1d00ae02480010476037c059835d0056182c334402b81be0004059835d030a01440628049011e02240608cb51dde031c75f951b043a36fc76e92670055031e047808901f9030609480b380a2037c000831506520304063808b011e0d8c0598f1b1d5a401c19c833b056e490c7f78f7d1fca41bc70140b380a2000418a81490c9602cc0e581c50ade527c50440b38192192c0008315281a0524024823b01be0a44043803106c602cc8ae833b01b903260288001031204ca028c049000208ec06f8291029201448cc94fd018a023c04480c91d5a0d740f18eef1d7e03f61cc830b1db9032609a808b011e06e48ff9243200a380c7f282750191014602480010476037c14883150292192c0cf808701160224a06860d0b124944018805100b203f46dc8ea71dc60d740f193dd1d723bac0ea8ee881fb0124000823b01be192c18a860d24a2181407e91e106c606ec33140fd80020c540a4855101bb192ca0680dc81bf4b3c00040c981120234402880b055e20b2062c64b01fa228a015c7af05f61eea000c0490c96021c045808d00564dac06f80010cd6199c45483c901923ffc0628a61294e2e847e793851d4a022c0468601096a135c7fe8ff30b32229417d8844818b0e4c06240c98c16095a062c08701d60ca4045808d1d4a3fd44348103020e0cec19c87848003049c33480df009200ac0918ea526d6192c043808b011a242483a941525be06a40e08fcf00020314761957d22cd03169f18931015a1172000c08d01163a949b58909282a3fdc334864b248637ec000860709ae52b47f9945f120205cc7894001811a022c7fa8ea50182032406280c71d8611f48bc9167066e3fe462e8f651dfe0002093c0df009200ac0918ea526d6192c04381f5024e161c9be8ebd22ce02b41c8957c824f00ac02480df0cca048c9b5864b0b0e06a44a9928682474dac325808b01121bf412b860d0c1619a40fa9535111215340568ea31d6614842f9875f1d55037e01580490c96037c12b860b0cce19a4aea953481bf04a4044808d197900ae024864b0056037c09180490116023c0468ffb04ae0ba409381a9052d049e047808b011a3fec0248123230e08ac7f282390dfa3fbc12b802b0c96199489e90170382135c7eb900504de40542cb882882470124015864b0116023c046866902463fec80686fd04ae0a4c89e87471fde08ac0e084d71fca3f5c802826f0732205a091c049025200aa06fc1bd024500ae325808f0112023476a8ead04ae00ac3358669026244f43a38fd480570224047808d1daa3ab48c381ed0056)) (q (ReplayFast.packedGroup 6 0x8340698e9f0c36265405581150169046e9e88e9f144104669f48015021a4be4070866b070a03fc009823d023241440454119a5f20434335838501fe004c11e80e127d2005430d95550117022c88e8898821b4be49f4801517e104160ca821f12b2096c5cf81fd141d040695e934323e903f689b88eb002103d6043834c81cf2d3c5489461180503360668bde81cb211c04088f881bb093c00940cd8b6e2d02063c0c717ca4f6462c40c781ca031c55a8c07147207f463480cd01ca031c603839d0e4a1a1455a82fb18b257b4af78c42819b0dac4848c58818f038462c40198ff246541be92f9047645a42c88197218e0062062c5e10cd100060008e9c818300048e040bd8002484a05dc0010199010e3df8042810f192c8ae92950afa46e432c833b0f52104a02fc0bb010e017c060800d07ae02ec05e822513721b5406289b30c5e528449040c5801a0f5c74d40c180be030402f800d07ae49d42e240bd817a0e5c063800d07ae49d447185ca817b2dcc3568b1680bf017c54980bb1566003436a8abf001a1044096405f801a02ec208805f16e62d4436a812d0f4d017e006805f048a0024287898a8177010405e80bb129a0024356898a817b1dcc05dc00901760cfc05e40c185fe29c205ecb51001a1e9c2a080bd05f6010457140bb8cb600241a680bb06960cfc549800d157e150405e8041018d02ee19f80bb0cb600241a640bb801a01d44038245233e0104604830b049e031c2a09082805326d459d8c54804331544d38a3a801b031407380c10042003401480e3234604d489b823d16624ca4389402998162fa463991d31bda08f41b380bb00250036010800d18d62fa40148c4718e6514c7e891d280532fa463993cf06cd003603780c1004200a407e800d0c4e2ef489b8ded2346004411e8135079603745ed896d20622f446dd8a1681bb04d4448937506da03d4aa3400d97d600a400692330022010455483d9156500369678283050e4b4418a838b2696187406e91a300220f2c9198135020a15ac00687a5212903f644c862718d9030601080c101fa04045f484d9150e1eac122854322690416559903113a9040607e8beb11222fa4a3c801481fb3ee401080c101fa0df49a5805122d23e0c08087f906fa19a4263916927ee55bc434804102060df49a581050217257481d410586fa00540958a3b29c226d2081cf57002504061be934b22d21fe4183891e81fb0df49a587f90cd2040426384bd01fa4e8c4ad8b0703de535c06c40fd8ff20df433484c7269603f40288a2481fb0c54080405186fa01444aa40e78182008406fcac728c231d206ecb3303120342062c0c501821412062c0210182031403740c9a12e0dcc1af40c5818a2c9c5638c7505f20aa413e95e50dca52dc12c80c9154a31e431284032c1d0326154827d26822fb2062c0c511c644da062cac1276a2c8a010c0c116be2e14538802116a20bfc0628b6701921e9c329878d0f2e1bd439480dd002627e411e82b123d22d0c5c18ae306d6255206ec86323f903265a882ff28a503160108b85018a032432b853524fa2dca064cb5114e203240ff877281931e5c394946916a103165c28a7100422d4432987970e522f9c01092d3128100865c280210ee6218c3f987a70a86195c3c987950d0a1d8406480c5170200a49f483810ae6028c279859f099227e40fb81de819319342b5915f018b2b8c0408b8080432e145b38773018a1e9c2a186570f261e5434287610041031619f877316e62d9c5c2853d018a2e1432b87950ec21e4c34293e9004215f445940c586a630a45a140c181820324062800916a103165b98a71072e0bfc5c080c510de03743d38b4301be2d9c9e593d30fed037e1b3823d1ba5037630d82ff16e649d49e58ad316cd0326060806f0192021c06f80dd072e2cec635915d069a425c5f440df878a03741cb8ab3028246a48ae834d15824f94471878b150d03761bd83c5136903260048a9328c2302a063d441286a2bfa060c04101822b8c591800914ba21641e08afe81830024127830b28820304062d4c724ea2d42060d44127ea2b0448a8a92817b13540a240b382825152047d1c526bd023650789df164227aa045c8bf168d02264938a76810f2dcc559805f98aa091402f913718b1017e62a83c50012300200cc199032e006407340559392271c022898f0ee601543d5837d12aa279c43c86c90dee017c7bf8b7d27c9017e4f38957008a263c1be89290ee626945bf903d056209f4179836525724fda02ac447008a263c3b987d700a2279ca2d405186fa1ee4145866b289a02ac1b281ef27c501164dd89c70ee601444d2804513620f6474d813516fa01542b18397139220d40c6890d06aa279c05e9431210d011602293d9088d0116494855f00a203844e1877313924cac2488045026a2e5c9068eb1024a2dfc98c844680a357b44e4404996e2280c04e8ae88057439c413400180024e940248051005600041cb808480a3010404780870166014445c888b057e233c028c08701661e5c39487070d8e023c000808b01120234028823d018203144738861111e4bfc193828b00be1fd409a9107016e4f5c99f91531da5031611e808f057e21fc42940c181161b1c0478089117a215c97f8887121a1faa028c08f0002014400988bd121a221a028c05111ce023c000802b111e) (ReplayFast.packedGroup 6 0x44013802f0025009e00e84110eba0032008c011004e00ac00e819f0016193c14e861b121a0a2c05080732c1a0b249c985f9069e46f436190cd1dda34c416a822723de3984026895300d501ce04880ab016204dc0c481850fd9009e0158011003a186c01380730ac62bf4011800b0102026c051862d011608f416480ab1799022e078808a8147186c35b866f0c2245d43218b5d1d1e4d7204dc61b0d6e158c3058285051219bc7c3839503da079caee40818ac6002c2ab818724bd01ce2c38027804600440788be88023009c005864f0022018e31385048023004432987930d0a018c06680fd17bd018e01380110046002c30c864f1132238428240118046018c008823d113214d404d80630046004411e889912da014e8e98b468023018c01180270016226429a80730c362704040805305e6514c008809ba26a2f4a040cbd112da2fa2008c5350ca61e5c39487950ec21e4c342945317762cfc4428bd30c72080410283a1234608fc124801107a218ec25482dd03a604e406040739132194c3c9868501022f4c03995ee8103194c3c6876701024f2c579407395ee0bec5df40638046009c32987930d0a1e343838ab517b622345a08bcf064257bc11e82f3019a014e92d80d52b9100be11e86530f1a1c1c09e4027805e014c41a806318e6315c013801080c7008c0178053259e0a1ca7e92d103120c5459983690716194c3ca87610f261a143c680d100de01cc03180838a7226a2031d3e100c62ad2039c02f00a620d4639406389aa028a029cbf100a6194c3c9868501f9014e5f8801117c60f645eb402f804608ec57c808117e1008e01185690e2615a49e3402b80160212013c3d91891008e0058085003a1684011801d0c4e0384009823d02b1008e005801d0136038c0708b8123a608f444a8012803b002c011401580820062005c3bd003a005400580b518e5005e0e493fb0399002e00e800b0c9e005c2b792532aea0d4c03140178a1600ac00e8015016a00bc00b81f7004e19ac2b98fad18d5005e017800b002e0ebca3d8994805f00741be8082804f010405c40178126009c00b809100e60722015c00b0412002c285802f005646e2017c38524220292015c21101a61f8c45d9196803b002c05a907f07024fa440d801d0fc608448f390972256034c4ca802f0a150076005801d0056014c013801700e64f1a029c02b00164fa4056820710360834155801d20fe193c487863127ae17e406c84ef00a61b0c93095b7088902b6015800b10360e0483f92a501a62ed2015c01d0ca61e543b093e90ae6002c40d838120fe02d428583730ade22649e3802b075e034c017c56f2422292c42f80ad23ee3c22015c6210c9e07dc0af859e803b194c3ca876127d215cc40d800b016a4ac400e80410a160dcc89e8899005607dc93e806f0a7e168a015c81b07024a941d792111782041c6f3401d870251d41d580cf01b64e9c07b830c801702d400584110019002e05a80bb003a002c1be895522d24d3a005c0b50016206c057400b817654cc005802b002600bc029c6a70d86506487d9160805f12ec3a0402b801654cc01583a91ae900ae00e861d0016153c015915b0976044c510402b801602eca99806f28da2cba005c0bb003a54cc069802b005e18cc06b907f098a039490a80ed00de002cad08c81294a435c02940eda74235d2072c0d3017600bc31984c5005654cc037801301ca455439f402f877a0074315802f002603949d3899481cb02d41d78381015f00545f4402f8c56007430d83bd0056034c90a802f132a03ac1d78117268a02bc1c0860b0206056c86b813f294900be013801700e62af2015c0d3017612ec319802f0056160c1c2866a81a70b94178402f897602ec3199399003a00ac076861b24fe02eca9980eb1176043c1f593ff12624a9a015c01d0c36193c05a8b1909e213a4ac98109242a00ac1658015047a308c45f8b80803b00bc7dc801d0107005405a8be8805f02d400e80151702007400a8999005e474c11e8013234604d4275903125c22b62017c0150f4e2ca4328878d0e0e51aa00ed58f01a600bc00e802ba7d20e0401583ae803b54cc28580e5003a01bc415808321dd03960379533017641fc20780e529aa002a072c06f2a6641fc05d840f0e7d00be285881b05ca563c99880d320fe02eca99806f01ca00bc207810a81cb206cac7933101a641fc05d953300de03fc072801d081e206c172907f02174844add873e81ff30a414783151e6d039640d82e52b1e4cc4069838120fe02eca9980b5222e0a4c7c18619185e0a641fa92112b7604cc0ba916081a7563ca99806f01ca14fc08e40bb8176563c05a801501a646e405d40ed870244ac10980eb277616049d640bb816a02ec00a80ed06fa2fa2076c0bb002a02d433480d38c4a31ca05dd53300de02d41cb838127d2206cab08573017603fc88b80ed26020d2411b898301a503b605a953301fe01bc05d93e92ac20e049d1839701d903fe9f4892d0712042c27140ed80de260c2b9911709ba034e194910b1f924064869811f1132111c16b84f3240502ee32987950ec24fa42b9956110360e0419493a3016a0e5c778852703e640ec26e898322164064869811d22420764923889905ae18c4033871b0b3a03b426580ba816b161c97c810d0232046c06980ff021a04649e8811b0a16))) (q (q (ReplayFast.packedGroup 6 0x1cc0308035082200fc0228003086210ac6af8d25003209d407c800f80f61a2c34686b123861a64ac58d3d01360bb469280031abe1974118800f0226042468682cb19960c4c37081a319fd003e04a929911362e2c679800f24ae33fa039c03500e610c464540779a4a000c6af864b0cba0b2c66585050cf6142c23388d280e7018401a8411008a000c32f865d00e6357c69284411b1e09d407c8039018656742bc8d9500b20202039c5cd0e2d01ae25c852880c300fc3258cb10bf200d431f8c8f245a48146504035808a192c2ff8cb11a4a368401a80a2808f000c6a9958b1a6900fe02385cd008a01dc01f841100c232646928d1f1a4610d400c8d1b00d601a60018d1301f2192cae180791a1e05c468b8353067a33a2030c0470006018464f8cb100d209bc0628c9a80d3018401f8cb1086a32940238077194e000c64f84110b9a031464d95bd2b15018601f841100ee011c2e680030c9600e40308d531b1e35e413a80f905a201ec345869323861c14ac58d350bc236442ec80831a8e363404a82e7104e0ebc685879f0735018601c804700ee00fc04f84110b9a000c31e8069086a357c6be85f1217609d407c82d100c20bbc03d807302261a2c6d38731178e54bc6ca40698072011c03b803f013e10442e68003088201a46a8827501f201ec34587312386562c69985e125f6361a039c1e1012101a601c84110b9a000c1d980a51a9e029c1388d4d1a5a17846b184b107f61cec34a83f91a0602ac0398069011d02ae16e84b10006000496a81dd02ee33ac66a81212461029e01c84110b9a000c03e868b0e62470c1fd8067096234b42f08d6280fb1044001807b07f201f40398d0302ee01a466a40a5876600e420885cd04ea03e403d868b0e620ff204fc4110b9a000c6d08cad1ab6362c21a803904ea03e46c1807b07661a2c39891c307f612c46d285e11a76019e11180ca807f01dc022864b00de027c6b0806f008a000c32680a3193e328c65382d100ce105465283eb08f2122c2338ca9191a12ac01f80f3054a1a040e981e1192e456c65740a380de000c325864d0cba108c20e8d7f1aa60fac24582cb198a0a944b1409f9932347c20e8d2280ef011c03b864b041d01de6588da1081200d632f865d00de00d403b8059018615e204dc5d91a95024620e84af0179023e0618cd4808f011c335408383c212cc05e4073800603e40778cbe808f18f432e8047012a025c06d86151f05011e25c8045000601cc00c87171b0a32c46af8d2501f209d4023811322b616ac277841108ce01ec34686990dae234c66584b51b2a0ed41ed865f0cba368428480690af1011e00187171abe32c40228d2504ea35f40398d850c9634341d780470d261c14378829d0a09011e4628da0803300646528047193101ce325914900e610d42fb4073808a000c6588d5f1a4a35f46c780f904ea00e4030915b104e16ac208914500f6119c245868d19961a644694061996200e40018d5f04ea0b4432f864d0cba34340e9806109563654ac383bb08f2332c9bc87010af1018665880031abe03e403080bc808b01cc0224061883a3682022c083082208f4001865f0c96193432e80610862560c6588d5f1b4200ec07c80910af2555c69e8273059e570c349870526be023c090829d19e60c0c0b887b3008902460418061086256c2030c08300c21102045d08f049d018632580610bf21a849d38083000618f41a983570116478419e83af0be6044c0f28630811718fc9164083836a01bc65880351b41020632683bb08f20fca030c06100e6359a03bc64d08564932039c05b0006193432e824f0d86094c1f9848b02290186001864b1a9a328401d8d730bfe17e421884110b9a35a46b780611a62570c035c68b0e621e72030c0031a9a03e432f865d1462555c6bb809f096205dc96a40358846361200cc03b0072346a00bc96701b1000e001957500a6005c18283072785005e001864b049e009c33d8d1707460ea4127864b0cf6340490880032aea014c32f92950cd224245258625020e006465c8017222e286c0d18cf4800700d400180730cba192c029863d0c7e0b8c91b87830bde01ac3329088806b000c0398a430cba2a6414e920b0c960d3c0298d650cd619a44848775265e20643128d072b7648dc6b681d32b5e1e0c66180611a6201ac01a82d9081256546b58465087901ce325834f0c9a093c68b8063802219ea001c6410c96000c17182e10681000e8f880530c96141494e92370e960a7403185cd0c961934208840906ae5604ada8d071ada35a4252824d00060ffc6b38ced0e66058434c94a3109656ca035c64b00c717fc1ab8d7280a7192c2fc8c8a805f044410d40278c9a0042011c67b19a100760208010802703cc15283028023007400880230016009c0098ab501ce2adc8d88a328027002c013802f0c9e00440098053069e269c5068a45143a276412d86e7148228644f48b5704d208cc4824053804e00bc008802300a622648188a1880a7002c3278062805f008c3d3800b0022009c53a8b77142a01dc5aa40278022038a010ca1512e22d52009c01d005e00440718023004e01bc04188bf047a004c3ae8020805f002c00880e30046009c03780830f4e28545bb8b552806060ca7440278016193c01780a70022009c009824f0022009c009823d005e189c89b8052805f) (ReplayFast.packedGroup 6 0xec03d803702a2334c2bc8065000a177c66d403b8d161a4c8e187052b120c0c1668d2a807300d4325865d0006093c847822100361a842e6801f0d16470cac483571a6100d632584110bfe325200fc64d00f600dc0a895b2802f006432e80030026093c8478221058e192c00380530b9a00040078cab193618d4ac48cb119661b8c2ff85df0e76104401a40078032014c000800f0006192c32e8017049e0b1c00f80071956326c6508c9d196217fc20885cd0c960d4c19482630dc61cec31a8cb30bbe00d2003c65d0006093c847801b058e1b0c350864b0c9a30841398d391a7a17fc003884d19a605dc69d4007882234f42e680391a66001c345873124ba102469a40398c9a3b64ac395b71a6a34dc05b921702a61cec01d8cd2803f006432e80030002005c127908f00360b1c36186a100a61734007864b0c9a355c64f8d431a5a35346108d5f0bfe104401c8d511e52561cadb8d5b1aaa02dc00f921702a61cec66a803b8d2a41b201cc5cd0006192c2048d5324ba1ce48da83530652098a00fc0030c9a05dc4268cd48033003c0018019049e08ac15b829d04a6016c02b801f1aae327c65f8d5119aa11bc210939d02ee356a00fc01f003208ac129805700b6093c14e82b700a60004007864b007209cc69c8cbb1a66334c69e92bb08de108434d939d1a6a05dc31a85df1b4900e60078019056e08ac129805b049e0a74029864b0075007e00c82b7001e08ac129805b00ae00cc127829d00a60004325801f007200ee6558c8d194a18d495d8cb119661a6c2ef8ca68073197432f849f0c96193401c8cc91b02337438e84111232004404440398b9a18d401c8d851a66361c00285df1afd00e62e694b90d161a34398869924ba4aec6658ccd0bbe331200fc0031aae327c65f8d510b4e52e200cc0030026357c00180131a2600046968223193e00e40078c211aae192c00b80530b9a17fc20892b70d16470c130958d0bbe235c6a940138c96000400b80530b9a003c001865d003e00646558c9b0c6a562c6588cb30dc617fc00985df0e7610441658035994e54bc92e95b88033014c3258001002e007c2e6800f0006197461080191a7218d469e8d410bfe004c2ef8411059634d495b868b0e62485c92e8d372b0e34ca00cc0530c96000400b801f00721734007958b0dba470c34c868b2b86104400c85ff1b3601dca5c90b11b09007e2e68001001e32646878d21000a18d468f8d250bbe34a200bc017003e32641398d0e803f09d400f40178006327c68982711a59004e02985cd0c9617fc20880130002003c0018017193e344c6968c21256e19ec34592652386112200bc5cd0c6a011c64c8d0f1a5200142ef8d1e802700040078003195634e46ab8d21184209cc8db958a8003003c001864b0cba096400085f9272a32c46af8d9b0026005c69282c504ea19ec53186350e31005e001865d0452022a009c29d049e000c6af8d25053e352a000c035001e00ec01f8019002e00d4007801300010066007864b082217fc6404013849e173400985e11b36363c6928275284d004e3258505072e093c2e680130c6a34a413a803911ae3642009cd9f1b12348416982750072023c34586930e621c14a9780131b26561c66440018c9600fc00b824f006a173400780450bc217fc00c841100023622022cc8114cd006600c85cd0c7a192c2f685ff082218d46c88d871a524974911808e807f00d400785e30bd6366c31a8da8802f00d40078017007732c42f08cb30c6a32aa00bc035001e005c6c48d8f0bc218d46c84017806a173400780030cba00ec2f08d9b190201bc21f801705963494ac38039011e00fc6ca403b853a00d42e6800f0c7a192c2f685ff0822011400080611b0e00ec92e87330e761a6434a92bb011e333402e8d2880c318d401a4001800630843258d9f1b020b4c0008d6d06a60ce419e8d7b03ba33c2022c0030cba005c1659587008a34846c9803925fa023a022c6351a52365c01c808f007f488c90b40358b9a003c001865d1abe355c64f85e30bc203ec6a98d63083600fc0228cbf00c20b14a908d4d00da0cf46a78ceb05ba0774000867d006a3542030c003001e357c2f18d531aae00fc68980478c96193403140458006357c6ab803f1a26192c326865d01320b2c031403f8006192c00b805d049e354465f829d00e100d6ac38d54802f016c917400f8c7e003c25b806a801f00d4022864b001e36846918431013e17e2007c061006a104401f8045000601cc03c800f086a006400b808100d2011c34580671a26570c68740678822000c0478d2d04e201f2023c0030e62470c041804700cd020e0018d131a1e344413986a881031044040868b0e62470c041841100060244033cd531a5a35441d9827100cd0246208804784ea562c023879d1a65005e0228035007e01840398079001e10d400c8411002e08c48e4806901021a2c3988d690f3a359a040c00307f2340c0478d0080d3044c44d401785da10d420880030cba0b14040868b00d210441fc80030cbe192c32e808f1a06079c434867b002e1412047c27529e50206001865d058a10d42088731010602046a2879d1a8d020e2088d1f0f3a346a040c7310822000c0408d530f3a3542040c4110c9609d407c82cd053e01ec349870506060e5c1cd400f8822000c6af8d2504ea03e401c800e80f3)) (q (ReplayFast.packedGroup 6 0x5a006c041005a00540078011001a0084741806f005d008600a802d001e0044006813500de0cfc01a4015801e00b400684f50796511c74b8074801f003c0198025004600b41aa800d067e20440278d08801f00540198025001a009ca23948d2ad6003c0aa8020804f009400a8479004d00ce00a8025256211ec013c4f50036009a00ac025001a0cfc274400f8ad6003c00a402f8f4e51cc0234025804a00b400685fe804b00b401180e8801b13d4011802f004a00b4282840927460034b078028805f00b401285f9005a01e41278d26805b00249b3802380aa13d401984f5005a4c6c01192a1005e01640a3833f007601245f8833f09ea00b498d802325420164019802f028e00e401d8b490093051c02c802d183630bc1ef8e08807743e4238823a80734c6c950802d079600bc09a802116120194a388a528067024c04b8084804700cc0114035808e51c43d3403380364fa2018c0610022017402a80711c1a039a015c039028600ea013c055003d005e00987a70066009c00b81fd00a600ac1cb803500d60014437808700da18640338069003e0bec321805f251e183c175829127c61a8c01880a9093500ae01987a703fa005c01a806322721b34393802a804f1e9c1cb8017006a05f443782fb010e018c02484d3004e35643388cc0810f00140368086802f005c0294003809a006c001406f89aa01ba001c5550005021e2ab8002810b1564001406d88a6000a034c1910005019e0c9800280cb0634001405f8a06000a02ec563000501562af8002809b13f4001402f80b2059a00ac33f0029005e437800301c20afc00b402ba3ea00aa013d1bf0066012402b81fd017e00bc1878ec0802f186c1458017095a57444e08107004e1a749f1838d155e03aa013c38f004d005e11e80110b8e1d9c3bf805504aa1fec028890d0c42005c9b4863900d20bfc02640558142189c145864524aa0d3c2f340178052017403180170abe019c2ae805f00da0154032895500a20dac35e806080ab017400b855f00ce018c0a1855d25f2012e031806100964a7a00bc06325f20174070804b002e01740308055163e0bec0424017802e019a042c04100c9020e00195ed0051006e2c380028023004400d40818022041203fc011018d0126008804880fb0044046405580220152025c011009501ee008821e80f3004433d40778022244a03ac0110d9d01ce00882a080e300444f2406d8022232a035c01110ed01a60088c1080cf0044621406580222c52031c01116e101860088bfe80bf0044628405d802228b202dc01113d5015e0088b5880a700445a5404d80222b32023c011165901160088b02807f00445ec403d80222bea01dc01117c900e60088a1a806f0044547403580222ba2019c011140500ae0088a768053004400d8ad528c221ba013c19106c9008e016850480230044020802a8043544c001401f8aa6000a00dc0551726006c524813b003e30540fc8013043248340d58ccf02fa000ca89814e802f005c3bd401f97e6007697c800280372fcc00cd3d90005005e0be8f7680270384001400180020322007c00124a50036000940e80170004331400780021922002c5610007000c00480048007000c0038c0a8007000c5c0800780be0012001c00500be000c1cb93668007001c635800316460104014400395820bec14e83970482000a003c00d0822021c00240038616003400188e9049e420c4da854123fa31aa002c005000e1412002c01d0009001e005800581be2e12001c0050006001c0078447212e0d32007c005001e457402a400f802201040038084800b003400b80410026006463a800f000e30340fc800502761ffc5934019801e00142a294e0800b005c00281351d06000a002c013170a15140038b510ca21e54343800f03f200140bd40178026005c0088b84802f003c31780130822001c0088c0d17ba31640fc80b30d763e2a007c01313f228f42a28017001e4c3451740178006004c51e85450ca21e343838feb13f1004e001915d000e104407a40038006001c5de80030026285c00684d5270e2a1a009c8990007000c009805f18d5004e003800300be302c001800d0822017c0098181170207f426a8017270e2b0a00bcc73158202840808b228007000c003807e8007004c00380170006303200bc00d000e005c0018c7518de07f426a878705e60bec5938a6b0959005e5c287a70ca607f426a825c8027001c00980031479004e02f8a3a801f04ec0a08a2e800f0034005800918ea2e140039313164d001e005800918ea001c5c2921518961bb456340078016002463a8a3d170a31640a18b09158d001603a8a708007038c00880030ad6194c3cb872900820cfc01092352345000e008804101b90006000865d0006093c0268253045645f2001c0050186009c00080030c961974691867b24860b2a002c0010cbe193401e865d0006001416580270c96008a002d2430003000400780030c96014c2e68019000e001464f8d431a5a308435491c30d16004c20885ff1abd004e001864d256e01ec6898033006e1a840a88cd4800b192c003801900a61734000800f00061974009824f0d420a74847801b0442005c61080051a720b3cac491df23861c0c3458303072e007c20885ff1b3500160018c210cba093c847822100360a7435085cd0cbe193401a8039072e) (q (ReplayFast.packedGroup 3 0xe001834c8003457400040038012000604180030002000c01f8053007a00dc17c824100260c8444c94510e15000e01480130c36000c00c862701420a2c02185f9000a0d3c6988081209a1e444d740058c364eb402840038022014c01b800b00ba01540158b08800300642828001001e0074009800d0006016caf48047008a01cc7004003801e00740028003003600a4aae807d00f5000e009800d00fe050c906804d0036000c00f802902fa01b497f809d00950016007801d002a001401840158026003400a805b00ee011c19181fd0e0e1c841ce836b002f006c3354015803619ac1b592390021003e00e80570036) (ReplayFast.packedGroup 0 0x2000c00080170676006c8b28001003601343358333000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29692 : (runProg 6 (evenMask 217) (s29692,get4 s29692 0) p29692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h94 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s29692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4115,(R Z7341 u52 52),(R u1 Z4 1)⟩,⟨Z778,(R (R Z4948 u53 53) u90 90),Z778,Z778⟩,⟨(R u107 Z1793 107),(R Z5609 u45 45),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2748,Z6772,Z2748,Z2748⟩⟩,⟨⟨(R Z190 u84 84),(R Z4371 u29 29),Z7515,(R Z190 u84 84)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5103 u29 29) u84 84),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1956,(R Z5848 u53 53),Z1956,Z1956⟩,⟨Z3328,(R (R Z6879 u52 52) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4666,(R (R Z7766 u28 28) u52 52),(R u7 Z344 7)⟩,⟨(R u56 Z1201 56),(R Z5241 u114 114),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6294,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3546,Z7038,Z3546,Z3546⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4818 u29 29) u45 45) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u127 Z1586 127),(R (R (R Z5391 u45 45) u90 90) u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2435 127),Z6610,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3828,Z7189,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4152 u84 84),Z7402,(R u65 Z26 65)⟩,⟨Z811,Z4991,Z811,Z811⟩,⟨Z1831,Z5665,Z1831,Z1831⟩,⟨Z2825,Z6795,Z2825,Z2825⟩⟩,⟨⟨Z269,(R Z4438 u45 45),(R Z7578 u28 28),Z269⟩,⟨Z1079,(R (R Z5130 u45 45) u84 84),Z1079,Z1079⟩,⟨Z1977,(R Z5990 u28 28),Z1977,Z1977⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4743 u45 45) u76 76),(R (R Z7828 u52 52) u108 108),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5275,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),Z6382,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3615,Z7068,Z3615,Z3615⟩⟩,⟨⟨Z653,(R (R Z4853 u76 76) u114 114),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5446 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6694 u52 52) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R Z3895 u76 76),Z7222,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,(R Z7442 u52 52),(R u1 Z42 1)⟩,⟨Z875,(R Z5038 u53 53),Z875,Z875⟩,⟨(R Z1868 u108 108),(R Z5713 u53 53),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2953 121),Z6815,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4531 u114 114),(R Z7623 u108 108),(R u7 Z302 7)⟩,⟨Z1121,(R (R (R Z5166 u45 45) u84 84) u114 114),Z1121,Z1121⟩,⟨(R u71 Z2019 71),(R u61 Z6059 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3445,Z6941,Z3445,Z3445⟩⟩,⟨⟨Z456,(R (R Z4768 u76 76) u90 90),Z456,Z456⟩,⟨(R Z1389 u123 123),(R (R Z5330 u29 29) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2260,Z6446,Z2260,Z2260⟩,⟨Z3670,Z7096,Z3670,Z3670⟩⟩,⟨⟨Z693,(R (R Z4885 u53 53) u76 76),Z693,Z693⟩,⟨(R u65 Z1698 65),(R Z5521 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z6726,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨(R Z4010 u76 76),Z7275,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4283 u45 45) u90 90),(R Z7479 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R (R Z5067 u84 84) u114 114),Z940,Z940⟩,⟨Z1921,(R (R Z5775 u53 53) u114 114),Z1921,Z1921⟩,⟨(R u126 Z3207 126),(R (R Z6846 u28 28) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4576 u53 53),(R Z7714 u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z5198 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R (R u61 Z6155 61) u108 108),Z2067,Z2067⟩,⟨Z3505,(R Z6990 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4788 u76 76) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5356 u90 90),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R u61 (R Z6527 u52 52) 61),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3762,Z7153,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z725 7),(R Z4921 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,(R Z5546 u29 29),Z1743,Z1743⟩,⟨Z2646,Z6750,Z2646,Z2646⟩,⟨(R Z4059 u90 90),Z7312,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4126 u84 84) u90 90),(R Z7357 u28 28),(R u1 Z12 1)⟩,⟨Z788,(R Z4958 u45 45),Z788,Z788⟩,⟨(R u107 Z1799 107),(R Z5625 u45 45),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2758,Z6782,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4382 u29 29),(R Z7524 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z5108 u29 29) u84 84),Z1056,Z1056⟩,⟨Z1962,(R u61 (R Z5915 u28 28) 61),Z1962,Z1962⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z364 71),(R Z4695 u53 53),(R Z7789 u52 52),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5252 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,(R u61 (R Z6311 u28 28) 61),Z2151,Z2151⟩,⟨Z3566,(R Z7043 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z631,(R (R Z4824 u29 29) u76 76),Z631,Z631⟩,⟨Z1591,(R Z5398 u90 90),Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z6634,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3854,Z7194,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4163 u84 84),Z7406,(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z5007,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u52 52),(R Z5682 u45 45),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2864,Z6799,Z2864,Z2864⟩⟩,⟨⟨Z286,Z4451,(R Z7586 u52 52),Z286⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5140 u45 45) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6006,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),(R Z4749 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5292 u114 114),Z1341,Z1341⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6398,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3619,Z7075,Z3619,Z3619⟩⟩,⟨⟨(R Z674 u46 46),(R Z4861 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1649,(R Z5458 u114 114),Z1649,Z1649⟩,⟨Z2484,(R Z6710 u52 52),Z2484,Z2484⟩,⟨(R (R Z3978 u76 76) u84 84),Z7241,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4231 u114 114),(R Z7448 u28 28),(R u65 Z62 65)⟩,⟨Z884,(R Z5045 u114 114),Z884,Z884⟩,⟨(R Z1893 u45 45),(R (R Z5728 u45 45) u53 53),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z6825 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4547,(R Z7639 u108 108),(R u7 Z310 7)⟩,⟨(R Z1127 u94 94),(R (R Z5172 u84 84) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨Z3454,Z6954,Z3454,Z3454⟩⟩,⟨⟨Z484,(R Z4772 u76 76),Z484,Z484⟩,⟨(R Z1393 u123 123),(R (R (R Z5336 u29 29) u53 53) u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2323,(R u61 Z6471 61),Z2323,Z2323⟩,⟨Z3679,Z7102,Z3679,Z3679⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4899 u53 53) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5527 u29 29),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6733,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨(R (R Z4019 u45 45) u76 76),(R (R Z7288 u52 52) u108 108),(R (R Z4019 u45 45) u76 76),(R (R Z4019 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4290 u90 90) u114 114),(R Z7488 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5074 u29 29) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,(R Z5784 u53 53),Z1925,Z1925⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6857,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4628 u45 45) u114 114),(R Z7742 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5206 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z6178,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3515,(R (R Z6997 u28 28) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z548,(R (R (R Z4793 u76 76) u90 90) u114 114),Z548,Z548⟩,⟨(R Z1499 u125 125),(R Z5366 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2390 126),(R Z6542 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3778,(R Z7163 u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z740 71),(R Z4931 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,(R (R (R Z5560 u29 29) u45 45) u114 114),Z1756,Z1756⟩,⟨Z2655,Z6755,Z2655,Z2655⟩,⟨Z4071,(R Z7316 u108 108),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4134 u29 29) u84 84),Z7378,(R u1 Z17 1)⟩,⟨Z800,(R Z4967 u29 29),Z800,Z800⟩,⟨Z1818,Z5636,Z1818,Z1818⟩,⟨(R Z2767 u125 125),Z6786,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4392 u29 29) u45 45),Z7541,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R Z5117 u84 84),Z1067,Z1067⟩,⟨Z1968,(R u61 Z5959 61),Z1968,Z1968⟩,⟨Z3355,(R Z6897 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z368 71),(R Z4715 u53 53),(R Z7801 u52 52),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5262 u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6354,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3572,Z7055,Z3572,Z3572⟩⟩,⟨⟨Z641,(R Z4838 u76 76),Z641,Z641⟩,⟨(R u127 Z1597 127),(R (R (R Z5404 u53 53) u90 90) u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6650,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3861,Z7201,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4171 u84 84),Z7416,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z5014,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,Z5691,Z1850,Z1850⟩,⟨(R u127 Z2869 127),(R Z6804 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z290,(R Z4481 u45 45),(R (R Z7595 u28 28) u52 52),Z290⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5146 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6022 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3422,(R Z6928 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4755 u76 76) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5305,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R u107 Z2241 107) u123 123),(R u61 (R Z6411 u28 28) 61),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3642,Z7082,Z3642,Z3642⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4866 u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5482 u45 45) u114 114),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6717,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R (R Z3986 u76 76) u90 90),(R (R Z7253 u28 28) u108 108),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4254 u90 90),(R Z7457 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5058 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1903,Z5736,Z1903,Z1903⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z6832,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4562,Z7673,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R (R Z5181 u84 84) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2042 56),Z6114,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3470,(R Z6967 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4778 u76 76) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5344 u45 45) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2336,Z6502,Z2336,Z2336⟩,⟨Z3713,Z7123,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z710 7),(R Z4910 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1720,(R (R Z5534 u29 29) u45 45),Z1720,Z1720⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6737,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨(R (R Z4034 u53 53) u76 76),Z7298,(R (R Z4034 u53 53) u76 76),(R (R Z4034 u53 53) u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4299 u53 53) u90 90),Z7496,Z141⟩,⟨Z973,(R (R (R Z5080 u45 45) u84 84) u90 90),Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5823 u45 45) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z336 7),(R Z4643 u45 45),(R Z7749 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5223 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z6214,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3522,Z7009,Z3522,Z3522⟩⟩,⟨⟨Z555,(R Z4802 u76 76),Z555,Z555⟩,⟨(R Z1574 u29 29),(R Z5371 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2396,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z2396,Z2396⟩,⟨Z3784,(R (R Z7168 u52 52) u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z748 71),(R Z4939 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u114 114),(R (R (R Z5573 u29 29) u53 53) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2663 u123 123),(R Z6760 u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z4084,(R Z7328 u108 108),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u84 84),(R (R Z7393 u52 52) u108 108),(R u65 Z21 65)⟩,⟨(R Z807 u76 76),(R (R Z4973 u29 29) u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1823,Z5653,Z1823,Z1823⟩,⟨(R u126 Z2806 126),(R Z6791 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,(R (R Z4408 u29 29) u53 53),(R Z7557 u108 108),Z247⟩,⟨Z1074,(R (R Z5123 u53 53) u84 84),Z1074,Z1074⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨Z3373,Z6909,Z3373,Z3373⟩⟩,⟨⟨Z387,(R (R Z4735 u76 76) u90 90),(R Z7812 u108 108),Z387⟩,⟨(R u121 Z1277 121),Z5270,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),(R u61 (R Z6363 u28 28) 61),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3609,Z7061,Z3609,Z3609⟩⟩,⟨⟨Z649,(R (R Z4843 u76 76) u114 114),Z649,Z649⟩,⟨Z1614,(R Z5420 u29 29),Z1614,Z1614⟩,⟨Z2463,(R (R u61 Z6675 61) u108 108),Z2463,Z2463⟩,⟨Z3866,Z7208,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4191 u90 90),Z7420,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1863,(R Z5703 u53 53),Z1863,Z1863⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6811,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z294,Z4515,(R Z7608 u108 108),Z294⟩,⟨Z1112,(R Z5152 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6046,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3428,(R Z6936 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z450,(R (R Z4761 u76 76) u84 84),Z450,Z450⟩,⟨Z1372,(R (R Z5321 u90 90) u114 114),Z1372,Z1372⟩,⟨Z2256,Z6430,Z2256,Z2256⟩,⟨Z3649,Z7087,Z3649,Z3649⟩⟩,⟨⟨Z683,(R (R (R Z4879 u45 45) u53 53) u76 76),Z683,Z683⟩,⟨(R u65 Z1689 65),Z5492,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z6721 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z3998 u76 76),Z7267,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4274 u90 90),Z7465,(R u65 Z70 65)⟩,⟨Z917,(R Z5062 u84 84),Z917,Z917⟩,⟨Z1911,(R Z5766 u45 45),Z1911,Z1911⟩,⟨(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z6840 u28 28),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4570,Z7705,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R (R Z5194 u29 29) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2052,(R u61 Z6139 61),Z2052,Z2052⟩,⟨Z3491,(R Z6980 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z514,(R (R Z4784 u76 76) u90 90),Z514,Z514⟩,⟨Z1484,(R Z5350 u90 90),Z1484,Z1484⟩,⟨(R Z2346 u125 125),(R u61 Z6515 61),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3756,Z7145,Z3756,Z3756⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4915 u84 84) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5540 u29 29),Z1729,Z1729⟩,⟨Z2640,Z6741,Z2640,Z2640⟩,⟨(R Z4051 u84 84),Z7302,(R Z4051 u84 84),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨Z163,Z4330,(R Z7508 u108 108),Z163⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5092 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1951,(R (R Z5833 u45 45) u53 53),Z1951,Z1951⟩,⟨Z3323,(R Z6870 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z340 7),(R Z4652 u114 114),(R (R Z7755 u28 28) u108 108),(R u7 Z340 7)⟩,⟨(R u56 Z1195 56),(R (R Z5231 u29 29) u53 53),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2117 121),Z6266,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3531,Z7019,Z3531,Z3531⟩⟩,⟨⟨Z564,(R (R Z4809 u53 53) u76 76),Z564,Z564⟩,⟨Z1581,(R Z5377 u90 90),Z1581,Z1581⟩,⟨(R u127 Z2430 127),Z6574,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3792,(R Z7178 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z770,(R (R Z4944 u45 45) u90 90),Z770,Z770⟩,⟨(R Z1787 u43 43),(R Z5590 u45 45),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6766,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨(R Z4099 u114 114),Z7336,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4122 u84 84),Z7346,(R u1 Z5 1)⟩,⟨Z779,(R Z4950 u90 90),Z779,Z779⟩,⟨Z1794,(R Z5611 u114 114),Z1794,Z1794⟩,⟨Z2749,Z6773,Z2749,Z2749⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4376 u29 29),(R Z7518 u108 108),(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,(R (R Z5104 u29 29) u84 84),Z1051,Z1051⟩,⟨Z1957,(R Z5855 u114 114),Z1957,Z1957⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z361 71),Z4667,Z7769,(R u71 Z361 71)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3547,Z7039,Z3547,Z3547⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4819 u29 29) u76 76),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u127 Z1588 127),(R (R (R Z5393 u45 45) u53 53) u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2437 127),(R Z6614 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3829,Z7191,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4158 u45 45) u84 84),Z7403,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R Z5666 u114 114),Z1833,Z1833⟩,⟨(R u56 Z2831 56),(R Z6796 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z270,(R Z4439 u45 45),Z7581,Z270⟩,⟨Z1082,(R (R Z5132 u84 84) u114 114),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z5994,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4745 u76 76) u114 114),(R Z7835 u52 52),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5286 u45 45) u114 114),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2228 107),(R Z6386 u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3616,Z7069,Z3616,Z3616⟩⟩,⟨⟨Z654,(R Z4854 u76 76),Z654,Z654⟩,⟨Z1637,Z5454,Z1637,Z1637⟩,⟨(R Z2479 u64 64),(R (R u61 (R Z6695 u52 52) 61) u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3974 u76 76),(R Z7223 u108 108),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4223 u45 45),(R Z7445 u28 28),(R u1 Z43 1)⟩,⟨Z877,Z5040,Z877,Z877⟩,⟨(R Z1869 u108 108),Z5715,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2961 121),(R Z6816 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4532 u114 114),(R Z7625 u52 52),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R (R Z5167 u45 45) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6062 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3446,(R Z6942 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z459,(R Z4769 u76 76),Z459,Z459⟩,⟨(R Z1390 u123 123),(R (R (R Z5332 u29 29) u45 45) u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2261,Z6450,Z2261,Z2261⟩,⟨Z3672,Z7098,Z3672,Z3672⟩⟩,⟨⟨Z696,(R Z4887 u76 76),Z696,Z696⟩,⟨(R u65 Z1700 65),(R Z5522 u29 29),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u114 114),(R Z6727 u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨(R Z4011 u76 76),Z7278,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4284 u45 45) u90 90),(R Z7481 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5068 u84 84),Z943,Z943⟩,⟨Z1922,(R Z5777 u114 114),Z1922,Z1922⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6849,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R Z7723 u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R (R Z5200 u45 45) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z6162 u52 52),Z2069,Z2069⟩,⟨Z3506,(R Z6993 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4789 u76 76) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5359 u53 53) u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6530,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3763,(R Z7154 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z733 71),Z4926,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,(R (R Z5547 u29 29) u53 53),Z1749,Z1749⟩,⟨Z2649,Z6751,Z2649,Z2649⟩,⟨(R Z4060 u90 90),Z7313,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4127 u84 84) u90 90),(R Z7359 u28 28),(R u1 Z14 1)⟩,⟨Z794,Z4959,Z794,Z794⟩,⟨(R u107 Z1805 107),(R (R Z5626 u45 45) u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2761,(R Z6783 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4383 u29 29),(R Z7526 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R (R (R Z5109 u29 29) u84 84) u114 114),Z1058,Z1058⟩,⟨Z1963,(R u61 (R Z5947 u52 52) 61),Z1963,Z1963⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z365 71),Z4703,(R (R Z7792 u52 52) u108 108),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5258,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6322,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3568,Z7046,Z3568,Z3568⟩⟩,⟨⟨Z632,(R (R Z4830 u45 45) u76 76),Z632,Z632⟩,⟨(R u127 Z1592 127),(R (R Z5399 u53 53) u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2441 127),(R Z6638 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3858,Z7195,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4166 u84 84) u114 114),(R Z7407 u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z5008 u53 53),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,(R (R Z5683 u45 45) u53 53),Z1845,Z1845⟩,⟨(R u127 Z2865 127),Z6800,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z287,(R Z4455 u53 53),(R Z7590 u28 28),Z287⟩,⟨(R Z1099 u54 54),(R Z5141 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1990 7),Z6010,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3412,Z6925,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4751 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5294 u53 53),Z1358,Z1358⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6402,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3620,Z7077,Z3620,Z3620⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4862 u76 76) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5462,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2489,Z6713,Z2489,Z2489⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7244 u108 108),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4235,(R (R Z7449 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z887,Z5049,Z887,Z887⟩,⟨Z1899,(R Z5730 u45 45),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4548,(R Z7641 u52 52),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R (R Z5174 u53 53) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2035,(R Z6094 u52 52),Z2035,Z2035⟩,⟨Z3455,(R Z6955 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4774 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,(R (R Z5338 u29 29) u90 90),Z1427,Z1427⟩,⟨Z2325,(R Z6486 u52 52),Z2325,Z2325⟩,⟨Z3691,(R Z7103 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R Z703 u94 94),(R Z4904 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1712,(R (R Z5528 u29 29) u53 53),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6734,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R Z4022 u76 76),Z7293,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4291 u90 90) u114 114),Z7490,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5075 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R (R Z5817 u45 45) u114 114),Z1928,Z1928⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6858,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4631 u45 45),(R Z7743 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),Z5212,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,Z6190,Z2078,Z2078⟩,⟨Z3517,(R Z6998 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z550,(R (R Z4794 u76 76) u90 90),Z550,Z550⟩,⟨Z1553,(R (R Z5367 u90 90) u114 114),Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6546 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3780,Z7164,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z742 71),Z4935,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u114 114),(R (R (R Z5562 u29 29) u45 45) u53 53),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2658,Z6756,Z2658,Z2658⟩,⟨Z4079,Z7320,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4135 u29 29) u84 84),(R Z7379 u108 108),(R u1 Z18 1)⟩,⟨Z804,(R Z4968 u29 29),Z804,Z804⟩,⟨Z1819,(R (R Z5639 u53 53) u114 114),Z1819,Z1819⟩,⟨(R Z2769 u125 125),Z6787,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4399 u29 29) u114 114),(R Z7542 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z5119 u45 45) u84 84),Z1070,Z1070⟩,⟨Z1969,Z5962,Z1969,Z1969⟩,⟨Z3357,Z6903,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z369 71),(R Z4716 u53 53),(R Z7808 u108 108),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5263,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6358,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3575,Z7056,Z3575,Z3575⟩⟩,⟨⟨Z644,(R Z4839 u76 76),Z644,Z644⟩,⟨(R u127 Z1598 127),(R (R Z5406 u90 90) u114 114),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2454,Z6654,Z2454,Z2454⟩,⟨Z3862,Z7202,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4175 u53 53) u84 84),Z7417,Z35⟩,⟨(R u65 Z851 65),(R Z5015 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R (R Z5694 u53 53) u114 114),Z1854,Z1854⟩,⟨(R Z2874 u120 120),Z6807,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z291,(R Z4482 u45 45),(R Z7601 u108 108),Z291⟩,⟨Z1103,(R (R Z5149 u45 45) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3424,Z6931,Z3424,Z3424⟩⟩,⟨⟨Z436,(R (R Z4757 u76 76) u84 84),Z436,Z436⟩,⟨Z1368,(R Z5308 u53 53),Z1368,Z1368⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,⟨Z3644,Z7083,Z3644,Z3644⟩⟩,⟨⟨Z679,(R (R Z4876 u45 45) u76 76),Z679,Z679⟩,⟨(R u1 Z1663 1),(R (R Z5484 u45 45) u53 53),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z6718,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R Z3988 u76 76) u90 90),(R Z7254 u28 28),(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4259 u29 29) u90 90),Z7461,(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5059 u29 29) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1905,Z5745,Z1905,Z1905⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6834,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4563,(R (R Z7683 u52 52) u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5185 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2044 56),Z6118,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3471,(R Z6972 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),(R Z4779 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5345 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z6506,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3715,(R Z7124 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z713 7),(R Z4911 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R (R Z5536 u29 29) u114 114),Z1723,Z1723⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z6738 u28 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨(R (R Z4036 u53 53) u76 76),Z7299,(R (R Z4036 u53 53) u76 76),(R (R Z4036 u53 53) u76 76)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4300 u53 53) u90 90),(R Z7497 u108 108),Z160⟩,⟨Z976,(R (R Z5081 u84 84) u90 90),Z976,Z976⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5824 u45 45) u53 53) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3319,(R Z6865 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R Z4644 u45 45),(R (R Z7750 u28 28) u108 108),(R u7 Z337 7)⟩,⟨Z1182,(R Z5224 u29 29),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R Z6226 u52 52),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3524,Z7016,Z3524,Z3524⟩⟩,⟨⟨Z557,(R Z4803 u76 76),Z557,Z557⟩,⟨(R (R Z1575 u29 29) u63 63),(R (R Z5374 u45 45) u90 90),(R (R Z1575 u29 29) u63 63),(R (R Z1575 u29 29) u63 63)⟩,⟨Z2401,(R (R Z6562 u28 28) u52 52),Z2401,Z2401⟩,⟨Z3786,(R Z7169 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z749 71),(R Z4940 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u114 114),(R (R Z5575 u29 29) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2665 u123 123),(R Z6762 u52 52),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R Z4090 u45 45),Z7332,(R Z4090 u45 45),(R Z4090 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u84 84),Z7398,(R u65 Z22 65)⟩,⟨Z808,(R Z4977 u29 29),Z808,Z808⟩,⟨Z1825,(R Z5655 u45 45),Z1825,Z1825⟩,⟨(R u126 Z2807 126),Z6792,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z262,(R Z4414 u29 29),Z7558,Z262⟩,⟨Z1075,(R Z5125 u84 84),Z1075,Z1075⟩,⟨Z1974,Z5978,Z1974,Z1974⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R Z4736 u76 76),(R (R Z7813 u52 52) u108 108),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5271 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),Z6370,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3610,Z7062,Z3610,Z3610⟩⟩,⟨⟨Z650,(R (R Z4845 u53 53) u76 76),Z650,Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5421 u29 29),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2472,(R Z6682 u52 52),Z2472,Z2472⟩,⟨Z3868,(R Z7211 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4199 u29 29),Z7427,(R u1 Z39 1)⟩,⟨Z859,(R (R Z5030 u45 45) u114 114),Z859,Z859⟩,⟨(R Z1865 u108 108),Z5710,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6812,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4522 u45 45),Z7613,Z295⟩,⟨Z1114,(R (R Z5153 u53 53) u84 84),Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6050,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3433,Z6938,Z3433,Z3433⟩⟩,⟨⟨Z452,(R (R (R Z4762 u76 76) u84 84) u114 114),Z452,Z452⟩,⟨Z1373,(R (R Z5327 u29 29) u90 90),Z1373,Z1373⟩,⟨Z2257,(R Z6434 u108 108),Z2257,Z2257⟩,⟨Z3651,Z7088,Z3651,Z3651⟩⟩,⟨⟨Z685,(R (R Z4881 u45 45) u76 76),Z685,Z685⟩,⟨(R u65 Z1692 65),(R Z5510 u29 29),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6723,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3999 u76 76),(R Z7268 u108 108),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4275 u90 90),Z7469,(R u65 Z71 65)⟩,⟨Z926,(R Z5063 u84 84),Z926,Z926⟩,⟨Z1914,(R Z5768 u114 114),Z1914,Z1914⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z6841 u28 28),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4571,Z7707,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5195 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,Z6142,Z2057,Z2057⟩,⟨Z3498,Z6985,Z3498,Z3498⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4785 u29 29) u76 76) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1485,(R Z5352 u90 90),Z1485,Z1485⟩,⟨(R Z2347 u125 125),(R Z6518 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3759,Z7146,Z3759,Z3759⟩⟩,⟨⟨(R u7 Z720 7),(R Z4916 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,(R (R Z5543 u29 29) u45 45),Z1734,Z1734⟩,⟨Z2642,Z6743,Z2642,Z2642⟩,⟨(R Z4052 u84 84),(R Z7303 u108 108),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4339 u45 45),(R Z7510 u52 52),Z164⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5095 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1953,(R (R Z5839 u53 53) u114 114),Z1953,Z1953⟩,⟨Z3325,(R Z6874 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z341 7),Z4654,(R (R Z7759 u28 28) u108 108),(R u7 Z341 7)⟩,⟨(R u56 Z1197 56),(R Z5233 u29 29),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2119 121),(R u61 Z6271 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3533,(R Z7023 u108 108),Z3533,Z3533⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4814 u29 29) u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1582,(R (R Z5378 u53 53) u90 90),Z1582,Z1582⟩,⟨(R u107 Z2432 107),Z6582,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3823,Z7179,Z3823,Z3823⟩⟩,⟨⟨Z771,(R Z4945 u90 90),Z771,Z771⟩,⟨Z1788,(R Z5594 u53 53),Z1788,Z1788⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6767,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z4103,Z7337,Z4103,Z4103⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4123 u84 84),Z7347,(R u1 Z6 1)⟩,⟨Z780,Z4955,Z780,Z780⟩,⟨(R u107 Z1796 107),(R Z5613 u53 53),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2755,Z6779,Z2755,Z2755⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4377 u29 29),(R Z7520 u52 52),(R (R Z192 u76 76) u84 84)⟩,⟨Z1053,(R (R Z5105 u29 29) u84 84),Z1053,Z1053⟩,⟨Z1959,(R Z5864 u53 53),Z1959,Z1959⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),(R Z4675 u114 114),Z7777,(R u71 Z362 71)⟩,⟨Z1210,Z5248,Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R u61 Z6307 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3550,Z7040,Z3550,Z3550⟩⟩,⟨⟨Z628,(R (R (R Z4820 u29 29) u76 76) u114 114),Z628,Z628⟩,⟨(R u127 Z1589 127),(R (R Z5395 u45 45) u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2438 107),(R Z6622 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3830,(R Z7192 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4159 u45 45) u84 84),Z7404,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4996 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5670,Z1836,Z1836⟩,⟨(R u127 Z2862 127),Z6797,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z284,Z4443,Z7583,Z284⟩,⟨Z1088,(R (R Z5134 u53 53) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z5998,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R Z4746 u76 76),(R (R Z7844 u52 52) u108 108),(R u65 Z421 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5288 u45 45) u53 53),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u107 Z2230 107),(R Z6394 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3617,(R Z7072 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z657,(R Z4857 u76 76),Z657,Z657⟩,⟨Z1638,(R Z5456 u45 45),Z1638,Z1638⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6698 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3975 u76 76),(R Z7225 u52 52),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R Z7446 u28 28),(R u1 Z44 1)⟩,⟨Z879,(R Z5042 u114 114),Z879,Z879⟩,⟨(R Z1870 u108 108),(R Z5725 u45 45),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2962 121),Z6818,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4535,(R (R Z7628 u52 52) u108 108),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5168 u45 45) u53 53) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6074,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3447,Z6951,Z3447,Z3447⟩⟩,⟨⟨Z462,(R (R Z4770 u29 29) u76 76),Z462,Z462⟩,⟨(R Z1391 u123 123),(R (R Z5333 u29 29) u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2262,Z6462,Z2262,Z2262⟩,⟨Z3675,Z7099,Z3675,Z3675⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4890 u53 53) u76 76) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5524 u29 29) u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6731,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨(R Z4012 u76 76),(R Z7283 u108 108),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4286 u90 90),(R (R Z7484 u52 52) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5069 u53 53) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z5779 u53 53),Z1923,Z1923⟩,⟨(R u127 Z3257 127),(R Z6852 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4623 u45 45),(R (R Z7728 u52 52) u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5201 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,Z6166,Z2071,Z2071⟩,⟨Z3509,(R Z6995 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4791 u45 45) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5363 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6534 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3775,Z7155,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z736 71),Z4927,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,(R Z5549 u29 29),Z1751,Z1751⟩,⟨Z2651,Z6753,Z2651,Z2651⟩,⟨Z4063,Z7314,Z4063,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4128 u84 84) u90 90),Z7364,(R u1 Z15 1)⟩,⟨Z798,(R Z4960 u114 114),Z798,Z798⟩,⟨(R u107 Z1808 107),(R Z5630 u45 45),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2764,Z6784,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4384 u29 29),(R (R Z7529 u28 28) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1060,(R (R (R Z5111 u29 29) u53 53) u84 84),Z1060,Z1060⟩,⟨Z1965,Z5954,Z1965,Z1965⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z366 71),Z4704,Z7798,(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5260 u45 45),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z6342 u52 52),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3569,(R Z7049 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z635,(R (R Z4832 u76 76) u114 114),Z635,Z635⟩,⟨(R u127 Z1594 127),(R Z5401 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2443 127),Z6642,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3859,(R Z7198 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4167 u84 84) u114 114),Z7412,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1847,(R Z5685 u45 45),Z1847,Z1847⟩,⟨(R u127 Z2866 127),Z6801,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z288,Z4463,(R Z7592 u28 28),Z288⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5142 u84 84) u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6014 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3413,Z6926,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5296,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6406,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3633,(R Z7078 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4863 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5466,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2495,Z6715,Z2495,Z2495⟩,⟨(R Z3982 u76 76),(R Z7250 u28 28),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4239 u53 53),(R (R Z7451 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5052 u53 53),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1900,(R Z5732 u114 114),Z1900,Z1900⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6830,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4558 u45 45),(R (R Z7650 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5176 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2038 56),Z6098,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3456,(R Z6957 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4776 u45 45) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5341 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z6494 u28 28),Z2332,Z2332⟩,⟨Z3708,Z7107,Z3708,Z3708⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4905 u84 84) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1713,(R Z5530 u29 29),Z1713,Z1713⟩,⟨Z2613,Z6735,Z2613,Z2613⟩,⟨(R (R Z4026 u76 76) u114 114),Z7294,(R (R Z4026 u76 76) u114 114),(R (R Z4026 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4296 u90 90),(R Z7491 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z5077 u84 84) u90 90),Z969,Z969⟩,⟨Z1931,(R (R Z5819 u45 45) u53 53),Z1931,Z1931⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6859 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4635 u45 45) u53 53),(R (R Z7744 u28 28) u108 108),Z334⟩,⟨(R u71 Z1172 71),Z5215,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),(R Z6194 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3519,(R (R Z6999 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z551,(R (R (R Z4795 u53 53) u76 76) u90 90),Z551,Z551⟩,⟨Z1558,(R Z5368 u90 90),Z1558,Z1558⟩,⟨(R u126 Z2393 126),(R Z6550 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3782,(R Z7165 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z745 71),(R Z4937 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R (R Z5564 u29 29) u45 45),Z1760,Z1760⟩,⟨(R Z2660 u123 123),Z6757,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z4082,Z7324,Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4138 u84 84),(R Z7384 u108 108),(R u65 Z19 65)⟩,⟨(R Z805 u76 76),(R Z4969 u29 29),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1820,(R Z5641 u114 114),Z1820,Z1820⟩,⟨(R Z2770 u125 125),Z6788,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4403 u29 29),Z7547,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z5120 u84 84),Z1072,Z1072⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨Z3359,Z6905,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4733 u76 76) u84 84),Z7809,(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5266,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R u61 Z6359 61),Z2180,Z2180⟩,⟨Z3579,Z7057,Z3579,Z3579⟩⟩,⟨⟨Z646,(R (R Z4841 u45 45) u76 76),Z646,Z646⟩,⟨Z1600,(R Z5410 u90 90),Z1600,Z1600⟩,⟨Z2459,(R Z6666 u52 52),Z2459,Z2459⟩,⟨Z3863,Z7203,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4182 u84 84),Z7418,(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z5016,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,(R Z5696 u114 114),Z1856,Z1856⟩,⟨(R u56 Z2888 56),(R Z6808 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z292,(R Z4483 u45 45),Z7605,Z292⟩,⟨Z1105,(R Z5150 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R u61 Z6031 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3425,Z6932,Z3425,Z3425⟩⟩,⟨⟨Z440,(R (R Z4758 u76 76) u84 84),Z440,Z440⟩,⟨Z1369,(R Z5317 u90 90),Z1369,Z1369⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨Z3645,Z7084,Z3645,Z3645⟩⟩,⟨⟨Z680,(R (R (R Z4877 u45 45) u76 76) u114 114),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5486 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6719,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R Z3990 u76 76),(R Z7261 u108 108),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4263 u90 90),Z7463,(R u65 Z68 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5060 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1908,(R (R Z5762 u45 45) u114 114),Z1908,Z1908⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6835 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4566 u114 114),(R (R Z7695 u28 28) u52 52),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R (R Z5188 u53 53) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2047 56),Z6126,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3472,Z6976,Z3472,Z3472⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4780 u53 53) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5346 u90 90) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2344 u125 125),Z6510,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3725,(R Z7132 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4913 u45 45) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1724,(R Z5537 u29 29),Z1724,Z1724⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6739,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨(R Z4042 u76 76),Z7300,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨Z161,(R Z4307 u90 90),(R Z7499 u52 52),Z161⟩,⟨Z982,(R (R (R Z5082 u84 84) u90 90) u114 114),Z982,Z982⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5826 u45 45) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3321,(R Z6867 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R Z4650 u114 114),(R (R Z7752 u28 28) u52 52),(R u7 Z338 7)⟩,⟨Z1187,(R Z5225 u29 29),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6238,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3528,Z7017,Z3528,Z3528⟩⟩,⟨⟨Z559,(R Z4806 u76 76),Z559,Z559⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5375 u90 90),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u107 Z2428 107),(R u61 (R (R Z6563 u28 28) u52 52) 61),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3787,Z7173,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z751 71),(R Z4941 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u114 114),(R (R Z5577 u29 29) u53 53),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2700,Z6764,Z2700,Z2700⟩,⟨(R Z4091 u45 45),(R Z7333 u28 28),(R Z4091 u45 45),(R Z4091 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u84 84),Z7400,(R u65 Z23 65)⟩,⟨(R Z809 u76 76),(R Z4985 u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1827,Z5656,Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z6793,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R Z4415 u29 29),(R Z7559 u52 52),Z267⟩,⟨Z1076,(R Z5127 u84 84),Z1076,Z1076⟩,⟨Z1975,Z5982,Z1975,Z1975⟩,⟨Z3378,Z6911,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4737 u29 29) u76 76),(R Z7823 u108 108),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5272,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R u61 Z6371 61),Z2187,Z2187⟩,⟨Z3611,Z7063,Z3611,Z3611⟩⟩,⟨⟨Z651,(R Z4847 u76 76),Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5425 u29 29) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R u61 (R Z6683 u52 52) 61),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3875,Z7216,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,Z7437,(R u1 Z40 1)⟩,⟨Z864,(R Z5034 u45 45),Z864,Z864⟩,⟨(R Z1866 u108 108),(R Z5711 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2951 121),Z6813,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z296,(R Z4523 u45 45),(R Z7614 u108 108),Z296⟩,⟨Z1115,(R Z5155 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2016 71),(R u61 Z6055 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3437,Z6939,Z3437,Z3437⟩⟩,⟨⟨Z453,(R (R (R Z4764 u53 53) u76 76) u84 84),Z453,Z453⟩,⟨Z1375,(R (R Z5328 u29 29) u90 90),Z1375,Z1375⟩,⟨Z2258,(R Z6442 u52 52),Z2258,Z2258⟩,⟨Z3653,Z7090,Z3653,Z3653⟩⟩,⟨⟨Z687,(R (R Z4883 u76 76) u114 114),Z687,Z687⟩,⟨(R u65 Z1694 65),(R (R Z5513 u29 29) u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6724,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4002 u76 76),Z7273,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R Z4276 u90 90),(R Z7470 u108 108),Z87⟩,⟨Z928,(R (R Z5065 u45 45) u84 84),Z928,Z928⟩,⟨Z1919,(R Z5770 u53 53),Z1919,Z1919⟩,⟨(R u126 Z3204 126),(R Z6843 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4574 u53 53),(R Z7708 u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5196 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6150,Z2058,Z2058⟩,⟨Z3500,Z6986,Z3500,Z3500⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4786 u76 76) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1487,(R Z5353 u90 90),Z1487,Z1487⟩,⟨(R u126 Z2377 126),(R (R u61 Z6519 61) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3760,Z7147,Z3760,Z3760⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4917 u53 53) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5544 u29 29),Z1735,Z1735⟩,⟨Z2643,(R Z6744 u108 108),Z2643,Z2643⟩,⟨Z4055,Z7307,Z4055,Z4055⟩⟩⟩,⟨⟨⟨Z165,Z4342,(R Z7512 u28 28),Z165⟩,⟨Z1023,(R Z5097 u84 84),Z1023,Z1023⟩,⟨Z1954,(R Z5841 u114 114),Z1954,Z1954⟩,⟨Z3326,(R Z6876 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z342 7),Z4655,(R (R Z7761 u28 28) u52 52),(R u7 Z342 7)⟩,⟨Z1199,Z5237,Z1199,Z1199⟩,⟨(R u121 (R u107 Z2121 107) 121),(R u61 Z6275 61),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3534,(R (R Z7032 u52 52) u108 108),Z3534,Z3534⟩⟩,⟨⟨Z599,(R (R Z4815 u29 29) u76 76),Z599,Z599⟩,⟨(R u127 Z1583 127),(R Z5380 u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6594 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3826,Z7182,Z3826,Z3826⟩⟩,⟨⟨Z774,(R (R Z4946 u90 90) u114 114),Z774,Z774⟩,⟨(R Z1789 u43 43),(R Z5602 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6768,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨(R Z4107 u53 53),Z7338,(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R Z7356 u28 28),(R u1 Z7 1)⟩,⟨Z787,Z4956,Z787,Z787⟩,⟨Z1797,Z5615,Z1797,Z1797⟩,⟨Z2757,Z6780,Z2757,Z2757⟩⟩,⟨⟨Z194,(R Z4379 u29 29),(R Z7523 u28 28),Z194⟩,⟨Z1054,(R (R (R Z5107 u29 29) u45 45) u84 84),Z1054,Z1054⟩,⟨Z1961,(R u61 Z5907 61),Z1961,Z1961⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4679 u53 53) u114 114),(R Z7778 u108 108),(R u71 Z363 71)⟩,⟨Z1222,(R Z5250 u45 45),Z1222,Z1222⟩,⟨Z2136,(R Z6310 u28 28),Z2136,Z2136⟩,⟨Z3564,Z7042,Z3564,Z3564⟩⟩,⟨⟨Z629,(R (R (R Z4822 u29 29) u53 53) u76 76),Z629,Z629⟩,⟨Z1590,(R (R Z5397 u90 90) u114 114),Z1590,Z1590⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6626,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3832,Z7193,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4162 u84 84),Z7405,(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5006 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u52 52),(R Z5680 u45 45),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2863,Z6798,Z2863,Z2863⟩⟩,⟨⟨Z285,(R Z4447 u114 114),(R Z7584 u108 108),Z285⟩,⟨(R Z1097 u30 30),(R Z5138 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),Z6002,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3386,(R Z6922 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4747 u53 53) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5290 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R u61 (R Z6395 u52 52) 61),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3618,Z7074,Z3618,Z3618⟩⟩,⟨⟨Z663,(R (R Z4860 u45 45) u76 76),Z663,Z663⟩,⟨Z1640,Z5457,Z1640,Z1640⟩,⟨Z2482,(R Z6702 u52 52),Z2482,Z2482⟩,⟨(R Z3976 u76 76),Z7227,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4228,(R Z7447 u28 28),(R u1 Z45 1)⟩,⟨Z882,(R (R Z5043 u53 53) u114 114),Z882,Z882⟩,⟨Z1871,(R (R Z5726 u45 45) u114 114),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4539 u53 53),Z7636,(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R (R Z5170 u45 45) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),(R u61 Z6079 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3452,Z6953,Z3452,Z3452⟩⟩,⟨⟨Z473,(R Z4771 u76 76),Z473,Z473⟩,⟨(R Z1392 u123 123),(R (R (R Z5334 u29 29) u90 90) u114 114),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2266 u43 43),Z6466,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3677,Z7100,Z3677,Z3677⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4892 u76 76) u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5525 u29 29),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6732,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨(R (R Z4018 u45 45) u76 76),(R Z7285 u52 52),(R (R Z4018 u45 45) u76 76),(R (R Z4018 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4288 u90 90),(R Z7485 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6856,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4627 u45 45) u114 114),(R Z7741 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5202 u90 90) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6174,Z2074,Z2074⟩,⟨Z3512,(R Z6996 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z547,(R (R Z4792 u76 76) u90 90),Z547,Z547⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5365 u45 45) u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z6538 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3776,Z7158,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z739 71),(R Z4929 u45 45),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,(R (R Z5559 u29 29) u45 45),Z1753,Z1753⟩,⟨Z2652,(R Z6754 u28 28),Z2652,Z2652⟩,⟨(R Z4067 u29 29),Z7315,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4130 u84 84),Z7370,(R u1 Z16 1)⟩,⟨Z799,Z4964,Z799,Z799⟩,⟨Z1814,(R Z5632 u114 114),Z1814,Z1814⟩,⟨(R Z2766 u125 125),Z6785,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4391 u29 29) u45 45),Z7532,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R (R Z5113 u29 29) u84 84),Z1064,Z1064⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z367 71),(R Z4714 u53 53),(R Z7799 u108 108),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),Z5261,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6350,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3570,Z7054,Z3570,Z3570⟩⟩,⟨⟨Z638,(R Z4836 u76 76),Z638,Z638⟩,⟨(R u127 Z1595 127),(R (R Z5403 u90 90) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6646 u52 52),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3860,(R Z7200 u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4168 u84 84) u114 114),Z7415,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z5013 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z5687 u114 114),Z1848,Z1848⟩,⟨(R u127 Z2868 127),(R Z6802 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z289,Z4474,(R (R Z7593 u28 28) u108 108),Z289⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5144 u53 53) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6018,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3415,Z6927,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4754 u29 29) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5301 u114 114),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R u61 Z6407 61),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3635,Z7079,Z3635,Z3635⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4864 u53 53) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5467 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6716,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R Z3983 u76 76),(R Z7252 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,Z7454,(R u65 Z65 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5057 u84 84) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1902,(R Z5734 u53 53),Z1902,Z1902⟩,⟨Z3071,Z6831,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z318 71),(R Z4559 u45 45),Z7668,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5179 u53 53) u84 84) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R u61 Z6111 61),Z2041,Z2041⟩,⟨Z3458,Z6964,Z3458,Z3458⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4777 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5342 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2334,Z6498,Z2334,Z2334⟩,⟨Z3712,Z7120,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z707 7),(R Z4908 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1718,(R Z5532 u29 29),Z1718,Z1718⟩,⟨Z2632,Z6736,Z2632,Z2632⟩,⟨(R Z4030 u76 76),Z7295,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4298 u53 53) u90 90),Z7494,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R Z5078 u84 84) u90 90),Z971,Z971⟩,⟨Z1937,(R Z5821 u45 45),Z1937,Z1937⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6861 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4642 u45 45),(R (R Z7746 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5216 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z6206,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3521,Z7003,Z3521,Z3521⟩⟩,⟨⟨Z553,(R (R Z4797 u76 76) u90 90),Z553,Z553⟩,⟨Z1559,(R (R Z5369 u53 53) u90 90),Z1559,Z1559⟩,⟨(R u126 Z2394 126),(R (R Z6554 u28 28) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3783,(R Z7167 u108 108),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4938 u29 29) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u114 114),(R (R Z5566 u29 29) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2661 u123 123),Z6759,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z4083,Z7326,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4139 u84 84),Z7385,(R u65 Z20 65)⟩,⟨(R Z806 u76 76),(R (R Z4971 u29 29) u45 45),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨(R Z2771 u125 125),(R Z6789 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4407 u29 29) u53 53),(R Z7548 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R (R Z5121 u84 84) u114 114),Z1073,Z1073⟩,⟨Z1972,Z5970,Z1972,Z1972⟩,⟨Z3372,Z6906,Z3372,Z3372⟩⟩,⟨⟨Z386,(R Z4734 u76 76),(R Z7810 u52 52),Z386⟩,⟨(R u121 Z1276 121),(R Z5269 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),(R Z6362 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3606,Z7060,Z3606,Z3606⟩⟩,⟨⟨Z647,(R Z4842 u76 76),Z647,Z647⟩,⟨Z1606,(R (R Z5413 u53 53) u90 90),Z1606,Z1606⟩,⟨Z2461,Z6670,Z2461,Z2461⟩,⟨Z3864,Z7204,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4183 u84 84),(R Z7419 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z5017 u53 53),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z5700,Z1860,Z1860⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6810,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z293,Z4486,Z7607,Z293⟩,⟨Z1108,(R (R Z5151 u84 84) u114 114),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R u61 Z6039 61),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3427,Z6933,Z3427,Z3427⟩⟩,⟨⟨Z446,(R (R (R Z4760 u45 45) u76 76) u84 84),Z446,Z446⟩,⟨Z1370,(R Z5320 u90 90),Z1370,Z1370⟩,⟨Z2255,Z6426,Z2255,Z2255⟩,⟨Z3647,Z7086,Z3647,Z3647⟩⟩,⟨⟨Z682,(R (R Z4878 u45 45) u76 76),Z682,Z682⟩,⟨(R u1 Z1672 1),(R Z5488 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6720,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨(R (R Z3994 u29 29) u76 76),Z7266,(R (R Z3994 u29 29) u76 76),(R (R Z3994 u29 29) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4271 u90 90),(R Z7464 u108 108),(R u65 Z69 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5061 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1909,(R (R Z5764 u45 45) u53 53),Z1909,Z1909⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6837 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4567 u114 114),Z7698,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5193 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2050 56),(R Z6130 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3489,(R Z6978 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z493,(R Z4782 u76 76),Z493,Z493⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5348 u53 53) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2345 u125 125),Z6514,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3729,(R (R Z7133 u28 28) u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z716 7),(R Z4914 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R (R Z5538 u29 29) u53 53),Z1726,Z1726⟩,⟨(R (R Z2638 u52 52) u59 59),Z6740,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨(R Z4044 u76 76),Z7301,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨Z162,(R Z4308 u90 90),Z7505,Z162⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5086 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5830 u45 45),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3322,Z6869,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z339 7),(R Z4651 u114 114),(R Z7754 u28 28),(R u7 Z339 7)⟩,⟨Z1193,(R (R Z5229 u29 29) u114 114),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R u61 Z6247 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3530,(R Z7018 u108 108),Z3530,Z3530⟩⟩,⟨⟨Z561,(R (R Z4807 u76 76) u114 114),Z561,Z561⟩,⟨Z1580,(R (R Z5376 u90 90) u114 114),Z1580,Z1580⟩,⟨Z2429,(R Z6566 u28 28),Z2429,Z2429⟩,⟨Z3789,Z7176,Z3789,Z3789⟩⟩,⟨⟨Z758,(R Z4942 u90 90),Z758,Z758⟩,⟨Z1765,(R Z5579 u29 29),Z1765,Z1765⟩,⟨(R (R Z2713 u114 114) u120 120),Z6765,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨(R Z4098 u114 114),Z7335,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4151 u84 84),(R Z7401 u28 28),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),Z4989,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1829,Z5661,Z1829,Z1829⟩,⟨(R (R Z2821 u114 114) u120 120),Z6794,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z268,Z4431,(R (R Z7562 u52 52) u108 108),Z268⟩,⟨Z1077,(R Z5128 u84 84),Z1077,Z1077⟩,⟨Z1976,Z5986,Z1976,Z1976⟩,⟨Z3380,Z6912,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R Z4739 u76 76),(R Z7825 u52 52),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z5273 u53 53),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2188 u108 108),Z6374,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3613,(R Z7064 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z652,(R Z4852 u76 76),Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),Z5441,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6686,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3881,Z7220,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4211,(R Z7440 u108 108),(R u1 Z41 1)⟩,⟨Z873,(R Z5036 u114 114),Z873,Z873⟩,⟨Z1867,Z5712,Z1867,Z1867⟩,⟨(R u121 Z2952 121),(R Z6814 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z297,(R Z4530 u114 114),(R Z7619 u108 108),Z297⟩,⟨Z1118,(R (R Z5165 u45 45) u84 84),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6058,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3443,Z6940,Z3443,Z3443⟩⟩,⟨⟨Z454,(R (R Z4766 u76 76) u84 84),Z454,Z454⟩,⟨Z1379,(R (R Z5329 u29 29) u90 90),Z1379,Z1379⟩,⟨Z2259,(R u61 (R Z6443 u52 52) 61),Z2259,Z2259⟩,⟨Z3665,(R Z7091 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z689,(R Z4884 u76 76),Z689,Z689⟩,⟨(R u65 Z1695 65),(R (R Z5515 u29 29) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z6725,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z4006 u76 76),(R Z7274 u108 108),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4282 u45 45) u90 90),Z7474,Z88⟩,⟨Z938,(R Z5066 u84 84),Z938,Z938⟩,⟨Z1920,Z5772,Z1920,Z1920⟩,⟨(R u126 Z3205 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4575 u53 53),Z7713,(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z5197 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R u61 Z6151 61),Z2061,Z2061⟩,⟨Z3501,(R Z6988 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4787 u76 76) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1490,(R (R Z5355 u45 45) u90 90),Z1490,Z1490⟩,⟨(R u126 Z2380 126),(R Z6526 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3761,(R Z7148 u108 108),Z3761,Z3761⟩⟩,⟨⟨(R u7 Z723 7),(R Z4919 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1740,(R (R Z5545 u29 29) u114 114),Z1740,Z1740⟩,⟨Z2645,Z6749,Z2645,Z2645⟩,⟨(R Z4058 u90 90),Z7309,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4346 u114 114),Z7513,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1044 u29 29),(R (R Z5102 u29 29) u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1955,Z5845,Z1955,Z1955⟩,⟨Z3327,(R Z6878 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z343 7),(R Z4659 u53 53),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u7 Z343 7)⟩,⟨(R u56 Z1200 56),(R Z5239 u45 45),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6286 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3545,Z7037,Z3545,Z3545⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4816 u29 29) u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1585,(R (R Z5390 u45 45) u90 90),Z1585,Z1585⟩,⟨(R u107 Z2434 107),Z6602,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3827,Z7188,Z3827,Z3827⟩⟩,⟨⟨Z777,(R Z4947 u90 90),Z777,Z777⟩,⟨(R Z1790 u43 43),Z5606,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6771,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z4114,Z7340,Z4114,Z4114⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29692 ok29692)
