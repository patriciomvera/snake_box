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
private def s26509 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870114827) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 864785693166534700) (lf 10805813393) (lf 10805813393)) (node (lf 127007486189767) (lf 114359142055956) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307833036972) (lf 8191246158425383026700) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 106507) (lf 1008922871206674443) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 123152013983796) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 1103490771766001706) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293453) (lf 7305703369191469744150) (lf 3293453) (lf 3293453))) (node (node (lf 10805715081) (lf 954865386053599260) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 981894682815037504) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922882998292) (lf 5903588682303826657288) (lf 186922882998292) (lf 186922882998292)) (node (lf 3309887) (lf 7674638258362913259556) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 116560715481128) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 128657894621280) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018337) (lf 8781442887394336833544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473785) (lf 1071964470836396100) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1335435) (lf 119858981683211) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 128657491591212) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 1103496268250480666) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007251) (lf 693635712381304852) (lf 2007251) (lf 2007251))) (node (node (lf 112709673787525) (lf 123152013983755) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055082509) (lf 7822320307239519846454) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 15570698288) (lf 7449731147) (lf 7449731147)) (node (lf 3326231) (lf 7674566195271317061658) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 918820092602056732) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 1053965470992695360) (lf 169328347742228) (lf 169328347742228)) (node (lf 122059885166742) (lf 6272568599774962565128) (lf 122059885166742) (lf 122059885166742)) (node (lf 3342663) (lf 7674728331454972461094) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236565) (lf 109957874253864) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624206496) (lf 2007224) (lf 106115624206496) (lf 106115624206496)) (node (lf 15772475619) (lf 1044943974328483848) (lf 15772475619) (lf 15772475619)) (lf 119857237516316))) (node (node (node (lf 4630814725) (lf 900825487650652224) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 14631256116) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410416455883) (lf 1103473179177041956) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007277) (lf 7305793440084505690132) (lf 2007277) (lf 2007277))) (node (node (lf 647199) (lf 864776894657396764) (lf 647199) (lf 647199)) (node (lf 1062946280693907620) (lf 900825491073204288) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395977) (lf 134705745215550) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227943) (lf 8191120065332397817882) (lf 3227943) (lf 3227943))) (node (node (lf 14295474325) (lf 9150620974244193681436) (lf 14295474325) (lf 14295474325)) (node (lf 855784546461073558) (lf 1117012567778066504) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999920078253801626) (lf 7674539163777948139528) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163))) (node (node (lf 720662262378037388) (lf 15705260072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530505150531) (lf 114358336749576) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643271) (lf 7305586270103599759372) (lf 128108608643271) (lf 128108608643271)) (lf 116553870016523))) (node (node (node (lf 581639) (lf 119860190306376) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 128656282812468) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 96768163708966) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293443) (lf 7305649325995941199894) (lf 3293443) (lf 3293443))) (node (node (lf 7600842271574581133446) (lf 102265050791964) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 128656552181836) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 134705745313866) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3522861) (lf 1044925284241145888) (lf 3522861) (lf 3522861))) (node (node (lf 10805764245) (lf 12482674728) (lf 10805764245) (lf 10805764245)) (node (lf 35738356211759) (lf 128656551477324) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 7674593206973476683784) (lf 123710025195727) (lf 123710025195727)) (node (lf 3539303) (lf 127557308973136) (lf 3539303) (lf 3539303))) (node (node (lf 14966595743) (lf 1008900880973856812) (lf 14966595743) (lf 14966595743)) (node (lf 954875284611965122) (lf 134702523580428) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16644907208) (lf 6494019602851450667020) (lf 16644907208) (lf 16644907208)) (lf 918828887084204043)))) (node (node (node (node (lf 548883) (lf 123154362794036) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 9150485875051465343020) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486430125394151096454) (lf 1103472078725873686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411994799) (lf 6493929535256949604372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155211) (lf 1117009265149542484) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 126450683117620) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 12349472816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3260687) (lf 8781442895090918227990) (lf 3260687) (lf 3260687))) (node (node (lf 14027071633) (lf 1116994972639232028) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 8486421113790339317824) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364932) (lf 1044912088490803208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3440961) (lf 7305766427282834440228) (lf 3440961) (lf 3440961))) (node (node (lf 102815008792731) (lf 15704997928) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 136354072559716) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 127555697967112) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3219847) (lf 936859779073704010) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 112162668904455) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 9150593961442522431532) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1103473178908606496) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1117015860944044043) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458380) (lf 9150503894947532996662) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448523) (lf 134703463465030) (lf 14027448523) (lf 14027448523)) (node (lf 3277083) (lf 6494001596149522546714) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 1053958871506911260) (lf 1220629) (lf 1220629)) (node (lf 1396149973036613654) (lf 1116998268758032448) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 66526963769417) (lf 7453160220494521352200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457357) (lf 936839987864404006) (lf 3457357) (lf 3457357))) (node (node (lf 1279039888305635348) (lf 1008918473160097832) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1103464381204840456) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1044949471886704648) (lf 15772442787) (lf 15772442787)) (lf 1116978477548142603))) (node (node (node (lf 13221568645) (lf 119859653468224) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 136351925076020) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314784459) (lf 134702523777060) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040845503) (lf 1044949472692011028) (lf 16040845503) (lf 16040845503))) (node (node (lf 1187975) (lf 1008892084880736284) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1035933479894564928) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 134703328460868) (lf 5436416017) (lf 5436416017)) (node (lf 3408169) (lf 7453277323980437848090) (lf 3408169) (lf 3408169))) (node (node (lf 1237015) (lf 102266124468264) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 1117002666804543560) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 7674566185375712411656) (lf 14832853205) (lf 14832853205)) (node (lf 3490145) (lf 7674737344151785357360) (lf 3490145) (lf 3490145))) (node (node (lf 990879889489035404) (lf 1117015860944044072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 134705744773128) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 6272586616372495335436) (lf 131407143526567) (lf 131407143526567)) (lf 123151745089547))) (node (node (node (lf 1630343) (lf 954875276826345483) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 1008918473160097844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495237412451287052) (lf 1103489671985922086) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3449251) (lf 7231871356900223533078) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 119857236836380) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 116560715612244) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 1103503968455868496) (lf 1745107) (lf 1745107)) (node (lf 3375413) (lf 7674737335355692335136) (lf 3375413) (lf 3375413))) (node (node (lf 12416458903) (lf 14630158376) (lf 12416458903) (lf 12416458903)) (node (lf 106115691405495) (lf 119860995326036) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321375) (lf 6494019600652427411464) (lf 15101321375) (lf 15101321375)) (node (lf 3375473) (lf 891817185730150462) (lf 3375473) (lf 3375473))) (node (node (lf 12819095703) (lf 7084369473998944649260) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 1103496267310956556) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411962059) (lf 8781415867995595816972) (lf 131407411962059) (lf 131407411962059)) (lf 94567060504620)))) (node (node (node (node (lf 1138821) (lf 126452897726516) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 918828888695078956) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 1103486372377247766) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 8781325800401094754324) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 14630871140) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 1117019159478976564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 1103490772168654896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3195157) (lf 891795195497594902) (lf 3195157) (lf 3195157))) (node (node (lf 1543675923) (lf 1053947876390469660) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 954868680830386240) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653250196) (lf 5903624711100845686792) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3547567) (lf 7010555472807673069606) (lf 3547567) (lf 3547567))) (node (node (lf 120409073885339) (lf 119859652853800) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047604256) (lf 128657893654624) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212065) (lf 855758701897170952) (lf 123710025212065) (lf 123710025212065)) (lf 85770966990876))) (node (node (node (lf 1409359877) (lf 14631256075) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 9150620983040286703660) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595131529) (lf 1103489671583268896) (lf 128106595131529) (lf 128106595131529)) (node (lf 2039929) (lf 6494019607249497178132) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 136348770959460) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 9150539923744552026166) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 16443179096) (lf 13893198023) (lf 13893198023)) (node (lf 3490077) (lf 747682206444732442) (lf 3490077) (lf 3490077))) (node (node (lf 46732801122309) (lf 1117012564825276444) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091763) (lf 981896882375196744) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 8781325793804024987656) (lf 122610379350219) (lf 122610379350219)) (node (lf 3342673) (lf 7674728333653995716650) (lf 3342673) (lf 3342673))) (node (node (lf 88521223397525) (lf 119860995194920) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (node (lf 195719848296484) (lf 6272559594774731063308) (lf 195719848296484) (lf 195719848296484)) (lf 9060122664))) (node (node (node (lf 11074183301) (lf 105559827677195) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1008911876090232884) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 1103490771363348516) (lf 129207314768067) (lf 129207314768067)) (node (lf 15973728446) (lf 6493947550754970746902) (lf 15973728446) (lf 15973728446))) (node (node (lf 1433739) (lf 774704901304713244) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 1008916280176803912) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1103512763743715396) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195179) (lf 909828290133966874) (lf 3195179) (lf 3195179))) (node (node (lf 1252030384766599174) (lf 954857684640038952) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015911211163) (lf 9150539935839179931724) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 6493992579054663139336) (lf 15101305037) (lf 15101305037)) (node (lf 3424613) (lf 909834889216999492) (lf 3424613) (lf 3424613))) (node (node (lf 6375612447) (lf 136355146301480) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 1103466580496564236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071984270166999206) (lf 7674539165976971395084) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 126450682626059))) (node (node (node (lf 9740205138888510980100) (lf 112156897542155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 1008922871206674484) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 114360350015526) (lf 130306155323595) (lf 130306155323595)) (node (lf 3211529) (lf 747680007421476886) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 1116978477548339228) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 14631256164) (lf 16040583343) (lf 16040583343)) (node (lf 1794259) (lf 16443572312) (lf 1794259) (lf 1794259)) (node (lf 3506485) (lf 7305658340891777351716) (lf 3506485) (lf 3506485))) (node (node (lf 12416360585) (lf 954863182198259752) (lf 12416360585) (lf 12416360585)) (node (lf 12953575607) (lf 1053965472334872660) (lf 12953575607) (lf 12953575607)) (node (lf 1827035) (lf 765686709349597192) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 1044943978355015748) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293661) (lf 918836590108311596) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 1103464382010146836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690250) (lf 792710506137124876) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1116987273641295883)))) (node (node (node (node (lf 1204359) (lf 15704612916) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1053958872580653100) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852101) (lf 1103472078994309146) (lf 48933703852101) (lf 48933703852101)) (node (lf 24696963120) (lf 7231817312605183361044) (lf 24696963120) (lf 24696963120))) (node (node (lf 81000833945388945089052676) (lf 136354072682616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 102266796015670) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 114361021104176) (lf 6376005711) (lf 6376005711)) (node (lf 3211543) (lf 6125039693076896153626) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 8265042150715703230492) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 119859653148736) (lf 12550824083) (lf 12550824083)) (node (lf 14899888326) (lf 7674512142180183867400) (lf 14899888326) (lf 14899888326)) (node (lf 3211591) (lf 792724799788285990) (lf 3211591) (lf 3211591))) (node (node (lf 8043492070650799079562) (lf 1116998268757737512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 1117019159478976612) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 1044942874816839688) (lf 123709958095008) (lf 123709958095008)) (lf 819740897712504843))) (node (node (node (lf 2483134469) (lf 15704998023) (lf 2483134469) (lf 2483134469)) (node (lf 29139809902597) (lf 105565599039540) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044945627757707400) (lf 134700912541728) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 25233924184) (lf 7305703368091958116372) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046286980775231620) (lf 136355146301451) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 1008906378800791606) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 1900728) (lf 16040714439) (lf 16040714439)) (node (lf 3244321) (lf 7231889373497756303386) (lf 3244321) (lf 3244321))) (node (node (lf 10537312403) (lf 9150593952646429409308) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 954873078876897352) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 6493947543058389352456) (lf 122610245001371) (lf 122610245001371)) (node (lf 3539285) (lf 882806693846089776) (lf 3539285) (lf 3539285))) (node (node (lf 121506572230797) (lf 1117009263874179112) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161633475) (lf 1103489669972656136) (lf 14161633475) (lf 14161633475)) (node (lf 196819964190790) (lf 8781316788803793485836) (lf 196819964190790) (lf 196819964190790)) (lf 12482576395))) (node (node (node (lf 1105927) (lf 128655745875979) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1116998268757737524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 134705745002532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3195139) (lf 6493974572352735019030) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 981879287236100124) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1117002671233892424) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1103503967784779846) (lf 123709085556881) (lf 123709085556881)) (node (lf 3391789) (lf 8781559990880253329434) (lf 3391789) (lf 3391789))) (node (node (lf 1302679) (lf 1035922479140667432) (lf 1302679) (lf 1302679)) (node (lf 104466155389082) (lf 1117012568046501964) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832738461) (lf 1044925282630533128) (lf 14832738461) (lf 14832738461)) (node (lf 3359079) (lf 108863999901766) (lf 3359079) (lf 3359079))) (node (node (lf 6375858207) (lf 900814488306352172) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 1103473177566429196) (lf 117111747322053) (lf 117111747322053)) (node (lf 136355080093896) (lf 1044925282898968588) (lf 136355080093896) (lf 136355080093896)) (lf 94567060111404))) (node (node (node (lf 9731907717) (lf 1117004867103031372) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 123159932829748) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 15570616358) (lf 121509793849485) (lf 121509793849485)) (node (lf 3326217) (lf 7674611229068567592982) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 819740900799725596) (lf 9731940489) (lf 9731940489)) (node (lf 3288703017) (lf 15704997988) (lf 3288703017) (lf 3288703017)) (node (lf 14698569875) (lf 134706148212846) (lf 14698569875) (lf 14698569875)) (node (lf 3424567) (lf 828759099465662500) (lf 3424567) (lf 3424567))) (node (node (lf 101165808402580) (lf 1116992771199516712) (lf 101165808402580) (lf 101165808402580)) (node (lf 105015911309471) (lf 1117009263874310228) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827023) (lf 7305703361494888349704) (lf 1827023) (lf 1827023)) (node (lf 3375481) (lf 1044949475913236548) (lf 3375481) (lf 3375481))) (node (node (lf 10625756967207516209168) (lf 1116994973712973868) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 113812943986883) (lf 1103478675661520916) (lf 113812943986883) (lf 113812943986883)) (node (lf 1071985919098699946) (lf 127555697999884) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 105557411659787))))) (node (node (node (node (node (lf 286725) (lf 14630838324) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 9150449846254446313516) (lf 12953329821) (lf 12953329821)) (node (lf 15503794375) (lf 134700107235348) (lf 15503794375) (lf 15503794375)) (node (lf 1957999) (lf 127552744783884) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 1035944469373550603) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 1035951066443415604) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301325) (lf 111062083518506) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162383) (lf 7453277321781414592534) (lf 3162383) (lf 3162383))) (node (node (lf 11879456905) (lf 119859250954268) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 1053952276852965440) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681532436) (lf 6493884492663606050824) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 792723700276658212) (lf 3350935) (lf 3350935))) (node (node (lf 10404098780955983101962) (lf 14631256104) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 1117015867520909408) (lf 12819292319) (lf 12819292319)) (node (lf 53332689952801) (lf 891813890416492552) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506553) (lf 936857580050448454) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597579) (lf 100064618643510) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 1117012565899018284) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 114359544709146) (lf 128106595147973) (lf 128106595147973)) (node (lf 2007219) (lf 8781343814799604269076) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 1035951066443415563) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 981894682143948854) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 1103512762401538096) (lf 6375989319) (lf 6375989319)) (node (lf 3162395) (lf 7305649328194964455450) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 1053954473460334620) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 9150593972437638709312) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332287332425) (lf 6493929528659879837704) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162443) (lf 882796792335859750) (lf 3162443) (lf 3162443))) (node (node (lf 18143888236557) (lf 128656282812456) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 2007272) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007363) (lf 7674755336560062316552) (lf 15504007363) (lf 15504007363)) (lf 119857236639755))) (node (node (node (lf 9463472261) (lf 954868679756480523) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275589) (lf 123157785346100) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509478091) (lf 1103475378200330276) (lf 129206509478091) (lf 129206509478091)) (node (lf 2007261) (lf 882786896731209748) (lf 2007261) (lf 2007261))) (node (node (lf 647215) (lf 918820090991149084) (lf 647215) (lf 647215)) (node (lf 1062946280693907596) (lf 918839889582719040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436448841) (lf 1103490773510832196) (lf 5436448841) (lf 5436448841)) (node (lf 3260711) (lf 8781415875692177211418) (lf 3260711) (lf 3260711))) (node (node (lf 14295408773) (lf 1117021360918298652) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 1008916274405441608) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 693629115311538184) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408225) (lf 7305766433879904206896) (lf 3408225) (lf 3408225))) (node (node (lf 990879889489084564) (lf 136354072559656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021443) (lf 134699301928968) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777095) (lf 7674521151578461880332) (lf 131407277777095) (lf 131407277777095)) (lf 14630838312))) (node (node (node (lf 1122439) (lf 119860189790219) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 1117002666804314164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 134702523793446) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 7674584207470803320854) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 864776894657495068) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1117004870257147980) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1103512764146368586) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211569) (lf 6494001599448057430048) (lf 3211569) (lf 3211569))) (node (node (lf 10134659209) (lf 105557411659816) (lf 10134659209) (lf 10134659209)) (node (lf 35738356211743) (lf 1117004865827799116) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321435) (lf 747672310840082440) (lf 15101321435) (lf 15101321435)) (node (lf 3162479) (lf 15570763864) (lf 3162479) (lf 3162479))) (node (node (lf 10671579287) (lf 94564711301164) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 12349177868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407546245323) (lf 828755799320117260) (lf 131407546245323) (lf 131407546245323)) (lf 954857684640038923)))) (node (node (node (node (lf 548899) (lf 123154631229492) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 7822338316140471222316) (lf 12953329809) (lf 12953329809)) (node (lf 1646665) (lf 1103473178237517846) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 7453160227091591118868) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269899) (lf 123159932829703) (lf 1269899) (lf 1269899)) (node (lf 129204361715875) (lf 15704293428) (lf 129204361715875) (lf 129204361715875)) (node (lf 8117504253868195217548) (lf 1103486374122078256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3293455) (lf 7674728322658879438870) (lf 3293455) (lf 3293455))) (node (node (lf 14027202705) (lf 981890282352541724) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 1053954475876253760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364884) (lf 8781280757807751200776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3473729) (lf 7674737337554715590692) (lf 3473729) (lf 3473729))) (node (node (lf 120407194837147) (lf 136351925076008) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 1117019166055792742) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 7231979435594699227144) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3416479) (lf 999913472794493008) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 112162668904459) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1035922479141126188) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 1103478676466827296) (lf 128106595147913) (lf 128106595147913)) (node (lf 134155586912434) (lf 7674584206371291693076) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 112710479093893) (lf 126452897726564) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 981901279213813814) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027448519) (lf 134703731900490) (lf 14027448519) (lf 14027448519)) (node (lf 3391773) (lf 7231871359099246788634) (lf 3391773) (lf 3391773))) (node (node (lf 29139004465171) (lf 9150539909450900865052) (lf 29139004465171) (lf 29139004465171)) (node (lf 170428463505446) (lf 9150620994035402981440) (lf 170428463505446) (lf 170428463505446)) (node (lf 1549291054346960968) (lf 7674521149379438624776) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3490125) (lf 7305703380186586021930) (lf 3490125) (lf 3490125))) (node (node (lf 1279039888305635340) (lf 112156897542184) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1103466580228128776) (lf 13356277955) (lf 13356277955)) (node (lf 1053968771877191842) (lf 127552476348424) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 1116978478823964700))) (node (node (node (lf 10000375941) (lf 1008911878707740736) (lf 10000375941) (lf 10000375941)) (node (lf 11074289796) (lf 918839882200645684) (lf 11074289796) (lf 11074289796)) (node (lf 120410416439491) (lf 1103486373316771876) (lf 120410416439491) (lf 120410416439491)) (node (lf 1949918) (lf 127553281654804) (lf 1949918) (lf 1949918))) (node (node (lf 1302673) (lf 85768618180636) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 918844287629230152) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 13154058308) (lf 6510223377) (lf 6510223377)) (node (lf 3457321) (lf 7674638252865355120666) (lf 3457321) (lf 3457321))) (node (node (lf 30238650327059) (lf 864785690750451752) (lf 30238650327059) (lf 30238650327059)) (node (lf 136352328261814) (lf 9150620998433449492552) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 720650713075810312) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 891809489148756016) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 15704293416) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 1103512759717183496) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 828747003226963980) (lf 127008828350631) (lf 127008828350631)) (lf 9060515880))) (node (node (node (lf 1122313) (lf 119860458741836) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 112156897542196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920055308) (lf 1103490771497566246) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 5435957261) (lf 1008892084880834588) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 128657089052756) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 134705745363024) (lf 14698586323) (lf 14698586323)) (node (lf 3391797) (lf 891800693055733792) (lf 3391797) (lf 3391797))) (node (node (lf 12416376969) (lf 123151745187880) (lf 12416376969) (lf 12416376969)) (node (lf 106115691405487) (lf 128657491918932) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321423) (lf 7231889363602151653384) (lf 15101321423) (lf 15101321423)) (node (lf 3408241) (lf 936853182003937342) (lf 3408241) (lf 3408241))) (node (node (lf 14966579351) (lf 8264961094718503436332) (lf 14966579351) (lf 14966579351)) (node (lf 954875284611965060) (lf 114358605185036) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407411962027) (lf 828759097855049740) (lf 131407411962027) (lf 131407411962027)) (lf 94564711235595)))) (node (node (node (node (lf 1204357) (lf 15703900167) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 9150503889449974857772) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 134700241453078) (lf 48933703852103) (lf 48933703852103)) (node (lf 1076488969238724782) (lf 6125012668180596998164) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 42333143965709) (lf 126458467762187) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633859947400709554314) (lf 136355146301492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 108863462883376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3227925) (lf 909809594007109654) (lf 3227925) (lf 3227925))) (node (node (lf 1812111379) (lf 9150449837458353291292) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1053958873922830400) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 6493920521460625080328) (lf 14967005383) (lf 14967005383)) (node (lf 3178821) (lf 7231916401692590342182) (lf 3178821) (lf 3178821))) (node (node (lf 120409073901723) (lf 1008911876090232872) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926222913568) (lf 1117015860944076896) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 7305793433487435923464) (lf 123710025113761) (lf 123710025113761)) (lf 85764591550475))) (node (node (node (lf 2483101701) (lf 14631256203) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 864791188308672564) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035209) (lf 1103490771094913056) (lf 128107132035209) (lf 128107132035209)) (node (lf 25233924184) (lf 7674611227969055965204) (lf 25233924184) (lf 25233924184))) (node (node (lf 7526974222789667537028) (lf 128658296324107) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 1008926175513018422) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1507416) (lf 14966972619) (lf 14966972619)) (node (lf 3522845) (lf 8781397861293667696666) (lf 3522845) (lf 3522845))) (node (node (lf 10182836931262867980292) (lf 1008892085149630492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 8265060189303468556360) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350171) (lf 5903651732698609958920) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391829) (lf 882798991359115306) (lf 3391829) (lf 3391829))) (node (node (lf 88521223397517) (lf 1008922871206674472) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 1103478674856214536) (lf 13624729795) (lf 13624729795)) (node (lf 195719848296484) (lf 6493920523659648335884) (lf 195719848296484) (lf 195719848296484)) (lf 3489988619))) (node (node (node (lf 13221666949) (lf 1035933476472012864) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 105559827677236) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 1103496268921569316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973728446) (lf 7453178242589612261398) (lf 15973728446) (lf 15973728446))) (node (node (lf 1695883) (lf 7084324429206577840156) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 109963645845576) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1103496271203270726) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244331) (lf 7453340374375221149722) (lf 3244331) (lf 3244331))) (node (node (lf 1252030385236402182) (lf 119858310512680) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 102816351084699) (lf 1008926176989413452) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 7305649318299359805448) (lf 15101304989) (lf 15101304989)) (node (lf 3457381) (lf 936856486981271620) (lf 3457381) (lf 3457381))) (node (node (lf 2080595991) (lf 819749693805723692) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 84671790792716) (lf 112713432342723) (lf 112713432342723)) (node (lf 1044962122311188646) (lf 8781343810401557757964) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 15703801867))) (node (node (node (lf 79791760605864921497911300) (lf 1035940071326973963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 116554944118836) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 134701315194918) (lf 114912724082829) (lf 114912724082829)) (node (lf 3227913) (lf 6494019608349008805910) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 7822239228152575868956) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 15705260218) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 1900632) (lf 1728707) (lf 1728707)) (node (lf 3522869) (lf 747687704002871332) (lf 3522869) (lf 3522869))) (node (node (lf 12416458889) (lf 1008906378532012072) (lf 12416458889) (lf 12416458889)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 828759097586614280) (lf 14967070879) (lf 14967070879)) (node (lf 3506545) (lf 7674755369545411149892) (lf 3506545) (lf 3506545))) (node (node (lf 53330676293649) (lf 954865387127341100) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736542807803314182) (lf 82473304375316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1071986469458690218) (lf 882806691430170636) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 100064618266676)))) (node (node (node (node (lf 1335431) (lf 136347495333899) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 9150539918246993887276) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 93468823470106) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317522141232) (lf 7305604288900155785236) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 81000834017446539126980612) (lf 136354072559627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 981890284097372214) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 134701986283568) (lf 7449747535) (lf 7449747535)) (node (lf 3227927) (lf 6272613645666841002010) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 900805694092541980) (lf 12013707411) (lf 12013707411)) (node (lf 837769598262853778) (lf 128657491755072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14899888278) (lf 666607517547266056) (lf 14899888278) (lf 14899888278)) (node (lf 3227975) (lf 1044931881713664038) (lf 3227975) (lf 3227975))) (node (node (lf 8043618172539944263818) (lf 918844280247222312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115288670369) (lf 136355146301540) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 8781532959386884407304) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 102265050595339))) (node (node (node (lf 4630618117) (lf 15704997899) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 109963645616180) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747592) (lf 10738139168) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712106216) (lf 7674638249566820237332) (lf 16712106216) (lf 16712106216))) (node (node (lf 253969) (lf 774704900767809564) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 9150593966940080570422) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 134706147819630) (lf 16040845519) (lf 16040845519)) (node (lf 3277089) (lf 7453250302382673575962) (lf 3277089) (lf 3277089))) (node (node (lf 14295408787) (lf 1035913683048103964) (lf 14295408787) (lf 14295408787)) (node (lf 855785096552530070) (lf 1008926176720977992) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 120410684874907) (lf 7231817306008113594376) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178841) (lf 891813893100847152) (lf 3178841) (lf 3178841))) (node (node (lf 88521223348365) (lf 123159932829736) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1103490769484300296) (lf 15235375299) (lf 15235375299)) (node (lf 196819964190758) (lf 6124994649384040972300) (lf 196819964190758) (lf 196819964190758)) (lf 105562176487464))) (node (node (node (lf 73735) (lf 128655746490432) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 954873077803057204) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 15570599972) (lf 1679437) (lf 1679437)) (node (lf 3227907) (lf 6125057705276382412822) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 774704904525938716) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 954875283671515212) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 134705745281094) (lf 123709085524113) (lf 123709085524113)) (node (lf 3440941) (lf 8781587012478017601562) (lf 3440941) (lf 3440941))) (node (node (lf 1499287) (lf 128654403534888) (lf 1499287) (lf 1499287)) (node (lf 102816283967642) (lf 1008918473428697164) (lf 102816283967642) (lf 102816283967642)) (node (lf 8265136760400524181660) (lf 6494001586253917896712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408231) (lf 127556637884486) (lf 3408231) (lf 3408231))) (node (node (lf 10805829787) (lf 918828887084269612) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 93467883945996) (lf 112713432342661) (lf 112713432342661)) (node (lf 16644907238) (lf 7305658327697637818380) (lf 16644907238) (lf 16644907238)) (lf 94561490010123))) (node (node (node (lf 13490069641) (lf 119860995612756) (lf 13490069641) (lf 13490069641)) (node (lf 10994466657705893576714) (lf 14630551604) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 1103512761730449446) (lf 130305886871693) (lf 130305886871693)) (node (lf 3178765) (lf 765694405930991638) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 9150404801462079504412) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 136351925076068) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (node (lf 3522871) (lf 7010555471708161441828) (lf 3522871) (lf 3522871))) (node (node (lf 101165137297544) (lf 105565599039528) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819325111) (lf 9150621005030519259220) (lf 12819325111) (lf 12819325111)) (node (lf 1826975) (lf 7674638242969750470664) (lf 1826975) (lf 1826975)) (node (lf 3408249) (lf 8781587035567761784900) (lf 3408249) (lf 3408249))) (node (node (lf 10805829789) (lf 7822284272944942678060) (lf 10805829789) (lf 10805829789)) (node (lf 13490512067) (lf 134702523645972) (lf 13490512067) (lf 13490512067)) (node (lf 15906726093) (lf 7453376395475658784780) (lf 15906726093) (lf 15906726093)) (lf 109960223064116))))) (node (node (node (node (node (lf 548869) (lf 14630158347) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 981894681472860204) (lf 15100813469) (lf 15100813469)) (node (lf 15503777987) (lf 134705744871444) (lf 15503777987) (lf 15503777987)) (node (lf 1648378493358686254) (lf 6124994653782087483412) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 352267) (lf 128657088217099) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 128657893621812) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 134705745051690) (lf 130306155323533) (lf 130306155323533)) (node (lf 3211535) (lf 7674638250666331865110) (lf 3211535) (lf 3211535))) (node (node (lf 14026940553) (lf 102265051185180) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 981896881838325824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522401300) (lf 7305541231908302716936) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3375425) (lf 1044931881579446308) (lf 3375425) (lf 3375425))) (node (node (lf 10404098780955983101962) (lf 123157785346088) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7084410014100092207262) (lf 126458467762276) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287299617) (lf 936849886690279432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539321) (lf 1044949476047454278) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1335443) (lf 105565599039499) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1008900881242652716) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 134705744920602) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 7305631310497920057364) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 128657893621771) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351106279510458404) (lf 8265042165009354391606) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 134702926594110) (lf 7449731143) (lf 7449731143)) (node (lf 3195163) (lf 7453223280784909303834) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1035933474257403968) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 7231799291609604079624) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293515) (lf 7674737338654227218470) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 954875276826345512) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1103458883646619656) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 909801897425715208) (lf 15504007331) (lf 15504007331)) (lf 1035913683047514123))) (node (node (node (lf 10000343173) (lf 119859653435456) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 12483067956) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410282221763) (lf 1103478676735262756) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941725) (lf 7674737328758622568468) (lf 1941725) (lf 1941725))) (node (node (lf 81605370723245044590002182) (lf 954848888546983964) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062944631225090188) (lf 119859653853248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 1103496271069052996) (lf 6510223437) (lf 6510223437)) (node (lf 3309863) (lf 7231916395095520575514) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670533) (lf 94561490010152) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 9150593976835685220424) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 8781343808202534502408) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440993) (lf 7674728336952530599984) (lf 3440993) (lf 3440993))) (node (node (lf 990879889489084556) (lf 123152013983784) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 9127526408) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777063) (lf 8781325796003048243212) (lf 131407277777063) (lf 131407277777063)) (lf 14630060043))) (node (node (node (lf 1237127) (lf 1008916276754251848) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 954875276826345524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 12349390886) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3326211) (lf 1044925283570057238) (lf 3326211) (lf 3326211))) (node (node (lf 1140957193) (lf 918820090991247388) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 119860996030548) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 134704133767248) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244337) (lf 1044926383752790048) (lf 3244337) (lf 3244337))) (node (node (lf 12416376981) (lf 112155286732840) (lf 12416376981) (lf 12416376981)) (node (lf 1432179870104207406) (lf 9150621000632472748108) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 15101321423) (lf 8191102041038283653128) (lf 15101321423) (lf 15101321423)) (node (lf 3285391) (lf 7674728344649111994430) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 1035922479140732972) (lf 12819095707) (lf 12819095707)) (node (lf 918844288368394372) (lf 1103490769752735756) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407546245291) (lf 7453250294686092181516) (lf 131407546245291) (lf 131407546245291)) (lf 119858310512651)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060515892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 981896880496148524) (lf 15100813457) (lf 15100813457)) (node (lf 44535120453701) (lf 1103478675795738646) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 1400971) (lf 123159932829707) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 136347495727156) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707800064226900869260) (lf 1103489672657010736) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3326223) (lf 882787996242837526) (lf 3326223) (lf 3326223))) (node (node (lf 7674638256168252833928) (lf 864776897073512476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995960976) (lf 9150503900445091135552) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098995421161226388) (lf 5534689829625983565832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3506497) (lf 891802892078989348) (lf 3506497) (lf 3506497))) (node (node (lf 102814874558611) (lf 918839882200645672) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 136355147104376) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 7305766411889671651336) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 127557308186704) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 116560715481099) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 128654403993644) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 96767761055776) (lf 128107132035269) (lf 128107132035269)) (node (lf 2040053) (lf 6494001592850987663380) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 126450683117579) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510409228) (lf 8265096208204882935862) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966989007) (lf 134704134553680) (lf 14966989007) (lf 14966989007)) (node (lf 3440925) (lf 7453232287984164061210) (lf 3440925) (lf 3440925))) (node (node (lf 46732801122323) (lf 119857237229596) (lf 46732801122323) (lf 46732801122323)) (node (lf 170428463505430) (lf 1117021363334217792) (lf 170428463505430) (lf 170428463505430)) (node (lf 1549304248486494280) (lf 675614716802023432) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3539277) (lf 792726998811541546) (lf 3539277) (lf 3539277))) (node (node (lf 1279038238836817932) (lf 128656551280680) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 1103469878763061256) (lf 13624713411) (lf 13624713411)) (node (lf 23891583044) (lf 1071931485487562760) (lf 23891583044) (lf 23891583044)) (lf 94567060045864))) (node (node (node (lf 11074117765) (lf 1008911876090232843) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 954868679756480564) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509461699) (lf 1103489671851704356) (lf 129206509461699) (lf 129206509461699)) (node (lf 1949886) (lf 6125012669280108625942) (lf 1949886) (lf 1949886))) (node (node (lf 1433745) (lf 128653329760284) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 954873084648259656) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1103503967650562116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3522857) (lf 792718202718519322) (lf 3522857) (lf 3522857))) (node (node (lf 10256632915856606773254) (lf 900814488306286632) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 954875277900152908) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 1044923083607244808) (lf 14832853149) (lf 14832853149)) (node (lf 3539297) (lf 936845485422542896) (lf 3539297) (lf 3539297))) (node (node (lf 2214846487) (lf 136347495727144) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 81373255860236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 7305604284502109274124) (lf 131407143297191) (lf 131407143297191)) (lf 6711214091))) (node (node (node (lf 40134926016521) (lf 119860458258443) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 1117004865827602484) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 1103492970520854566) (lf 114912724082885) (lf 114912724082885)) (node (lf 3547567) (lf 7453232285785140805654) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 85768618278940) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 1117009268303659092) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 1103512764549021776) (lf 14295916739) (lf 14295916739)) (node (lf 3424565) (lf 936836689329520672) (lf 3424565) (lf 3424565))) (node (node (lf 10805747849) (lf 6711312424) (lf 10805747849) (lf 10805747849)) (node (lf 106115691405471) (lf 1117012568583372884) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321375) (lf 7305676339897124077576) (lf 15101321375) (lf 15101321375)) (node (lf 3441009) (lf 7674737355146901635140) (lf 3441009) (lf 3441009))) (node (node (lf 14966841503) (lf 819749696892747820) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 134705744805900) (lf 1630279) (lf 1630279)) (node (lf 131407411765419) (lf 7305703363693911605260) (lf 131407411765419) (lf 131407411765419)) (lf 1035922479140667403)))) (node (node (node (node (lf 1335429) (lf 15704580148) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 981901278542725164) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 134705744887830) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449747505) (lf 6272586620770541846548) (lf 7449747505) (lf 7449747505))) (node (node (lf 42334217805837) (lf 15705260043) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 900822192269885494) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465227) (lf 1103492971191943216) (lf 5436465227) (lf 5436465227)) (node (lf 3277077) (lf 936831191771381782) (lf 3277077) (lf 3277077))) (node (node (lf 1812127763) (lf 7527172387765978988572) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 9150539929242110165056) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 7231790284410349322248) (lf 14967005335) (lf 14967005335)) (node (lf 3195205) (lf 7305703377987562766374) (lf 3195205) (lf 3195205))) (node (node (lf 120409073868947) (lf 105559827677224) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 9150621011627589025888) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 7674728314962298044424) (lf 123709890896033) (lf 123709890896033)) (lf 774704900767711243))) (node (node (node (lf 4630585349) (lf 12483067915) (lf 4630585349) (lf 4630585349)) (node (lf 24741763391493) (lf 1008906378532012084) (lf 24741763391493) (lf 24741763391493)) (node (lf 936859236700815496) (lf 1103496268653133856) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3080313) (lf 8781415872393642328084) (lf 3080313) (lf 3080313))) (node (node (lf 7527046280383705464964) (lf 1117019159478976523) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 119858982060086) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 134705074077790) (lf 16040714443) (lf 16040714443)) (node (lf 3178785) (lf 6494019610548032061466) (lf 3178785) (lf 3178785))) (node (node (lf 10182981046450943836164) (lf 8486511165991677591580) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 9150503904843137646664) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 6125012661583527231496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473749) (lf 7674755355251759988778) (lf 3473749) (lf 3473749))) (node (node (lf 86322065875085) (lf 116554944118824) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 134702523547656) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455)) (lf 100064618266664))) (node (node (node (lf 13221798021) (lf 1035933474257109003) (lf 13221798021) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 1035933474257109044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 134701180977188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3162371) (lf 7674539171474529533974) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 7527046286976412385308) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1035937877941076040) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 114362497499206) (lf 123709085556937) (lf 123709085556937)) (node (lf 3309867) (lf 909811793030365210) (lf 3309867) (lf 3309867))) (node (node (lf 12282159251) (lf 1008900880973791272) (lf 12282159251) (lf 12282159251)) (node (lf 104466155454634) (lf 119860458455116) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832804045) (lf 7674584199774221926408) (lf 14832804045) (lf 14832804045)) (node (lf 3506533) (lf 127556503666756) (lf 3506533) (lf 3506533))) (node (node (lf 4228112407) (lf 102266124533804) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 1103469879031496716) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 7305631306099873546252) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 136348502523944))) (node (node (node (lf 9740205152082650513412) (lf 128656551280651) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1333091880732508196) (lf 128657088217140) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 130305886871749) (lf 11140792358) (lf 130305886871749) (lf 130305886871749)) (node (lf 3260681) (lf 7231889371298733047830) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 981884784794320924) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 136354073100408) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 134706147213400) (lf 1728659) (lf 1728659)) (node (lf 3359031) (lf 1044926384021225508) (lf 3359031) (lf 3359031))) (node (node (lf 828750302433935496) (lf 100062269456424) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953575583) (lf 1035944469373681748) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 7010555456314998652936) (lf 14967070927) (lf 14967070927)) (node (lf 3539313) (lf 936856480538820676) (lf 3539313) (lf 3539313))) (node (node (lf 10625612834976808796176) (lf 102266124927020) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12027736546106405347334) (lf 1103472078591655956) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1071986469458493610) (lf 909828289194442764) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 12482674699)))) (node (node (node (node (lf 1597575) (lf 136348770959412) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 1008926174841929772) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 134702523695130) (lf 48933166948361) (lf 48933166948361)) (node (lf 24696717360) (lf 7453178241490100633620) (lf 24696717360) (lf 24696717360))) (node (node (lf 81000834017453136196747268) (lf 136354072715384) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 864791190724673590) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 11811881008) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 7305631313796454940698) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 9150485866255372320796) (lf 14161191059) (lf 14161191059)) (node (lf 20669964324) (lf 1117012567241195584) (lf 20669964324) (lf 20669964324)) (node (lf 14094483606) (lf 8191020976244990836744) (lf 14094483606) (lf 14094483606)) (node (lf 3260743) (lf 8781442903887011250214) (lf 3260743) (lf 3260743))) (node (node (lf 8043618172539877081226) (lf 954873077803057192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115624272048) (lf 1117021365884354662) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709957996704) (lf 7674737322161552801800) (lf 123709957996704) (lf 123709957996704)) (lf 864776894657298443))) (node (node (node (lf 2483200005) (lf 136351925198968) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969221) (lf 112162668904500) (lf 55528088969221) (lf 55528088969221)) (node (lf 12175202411205714526218) (lf 1103503965234642976) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712106168) (lf 792714904183635988) (lf 16712106168) (lf 16712106168))) (node (node (lf 647185) (lf 85765396955164) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 128655075082294) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1103490773108179006) (lf 1712209) (lf 1712209)) (node (lf 3162407) (lf 7674611231267590848538) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 128653330251804) (lf 117108525670547) (lf 117108525670547)) (node (lf 828762948696850582) (lf 1035947774485250120) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999920078253867210) (lf 7305604282303086018568) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277145) (lf 936849889374634032) (lf 3277145) (lf 3277145))) (node (node (lf 121506840682637) (lf 14630551592) (lf 121506840682637) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 1103492968507588616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 196819494158374) (lf 6272568601973985820684) (lf 196819494158374) (lf 196819494158374)) (lf 105557411561483))) (node (node (node (lf 188423) (lf 1116998268757737483) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 119860189790260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1103512761596231716) (lf 44535388921925) (lf 44535388921925)) (node (lf 3252619) (lf 6272631657866327261206) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 1053936881274028060) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 119860459159628) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1103512763877933126) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3457325) (lf 1071941381092212762) (lf 3457325) (lf 3457325))) (node (node (lf 12282159251) (lf 1116987273641295912) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 1053965471798001740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 7231871349203642138632) (lf 1826911) (lf 1826911)) (node (lf 3424615) (lf 936859785516154954) (lf 3424615) (lf 3424615))) (node (node (lf 10805829783) (lf 954857684640104492) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853765) (lf 1103478675124649996) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638249672) (lf 7674593209172499939340) (lf 15638249672) (lf 15638249672)) (lf 102266124468235))) (node (node (node (lf 900799099506311300) (lf 119860995194891) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1342097980676988938) (lf 15705260084) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 121510062301381) (lf 1103478677137915946) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195149) (lf 8781415873493153955862) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 900822190525055004) (lf 11879456909) (lf 11879456909)) (node (lf 4362477609) (lf 1117019163908309094) (lf 4362477609) (lf 4362477609)) (node (lf 48933972254741) (lf 5534653800828964536328) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244351) (lf 7231916400593078714404) (lf 3244351) (lf 3244351))) (node (node (lf 101165808402568) (lf 109963645616168) (lf 101165808402568) (lf 101165808402568)) (node (lf 12819325103) (lf 1117021364676395092) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 792708307113869320) (lf 1843297) (lf 1843297)) (node (lf 3424633) (lf 999906875724726340) (lf 3424633) (lf 3424633))) (node (node (lf 106113677910173) (lf 981890283426283564) (lf 106113677910173) (lf 106113677910173)) (node (lf 127007083520195) (lf 1103489670777962516) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906726061) (lf 7674737324360576057356) (lf 15906726061) (lf 15906726061)) (lf 112155286732811))))) (node (node (node (node (node (lf 286739) (lf 14630871092) (lf 286739) (lf 286739)) (node (lf 106113677893777) (lf 900814490185564204) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503843527) (lf 1103469879702585366) (lf 15503843527) (lf 15503843527)) (node (lf 16040943847) (lf 6272568606372032331796) (lf 16040943847) (lf 16040943847))) (node (node (lf 614411) (lf 1117009264881107028) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 1117015860944044084) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886822541) (lf 134702523875376) (lf 130305886822541) (lf 130305886822541)) (node (lf 3244303) (lf 792716003695263766) (lf 3244303) (lf 3244303))) (node (node (lf 11879587985) (lf 128655343976476) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 918839883811356736) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510330671253) (lf 7674476113383164837896) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408193) (lf 127555698196516) (lf 3408193) (lf 3408193))) (node (node (lf 1270031589404983306) (lf 12483067944) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1581121) (lf 15705260132) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 101164197281800) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 127556637098054) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 109963646165064) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1053965469650518060) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035271) (lf 1103472079396962336) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 1117015861950873696) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068262641749675245580) (lf 9150485880549023481910) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 134703329247300) (lf 7449862223) (lf 7449862223)) (node (lf 3244315) (lf 6272640667264605274138) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 954848889621086236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 128655746170944) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 7305586267904576503816) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391821) (lf 891803991590617126) (lf 3391821) (lf 3391821))) (node (node (lf 18143888187405) (lf 119860458258472) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1103463281693196296) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 936823495189987336) (lf 15772442819) (lf 15772442819)) (lf 128653329661963))) (node (node (node (lf 11074084997) (lf 119859652853771) (lf 11074084997) (lf 11074084997)) (node (lf 11544076450) (lf 15704997940) (lf 11544076450) (lf 11544076450)) (node (lf 129206375243971) (lf 96768029491236) (lf 129206375243971) (lf 129206375243971)) (node (lf 16376496348) (lf 8191246162823429537812) (lf 16376496348) (lf 16376496348))) (node (node (lf 1187979) (lf 119857236738076) (lf 1187979) (lf 1187979)) (node (lf 1062946280693858444) (lf 105565599334464) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223433) (lf 114362363281476) (lf 6510223433) (lf 6510223433)) (node (lf 3326247) (lf 7305703371390492999706) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 819749693805658152) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 128656283041864) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 7305631303900850290696) (lf 15101305051) (lf 15101305051)) (node (lf 3473761) (lf 882802289893998640) (lf 3473761) (lf 3473761))) (node (node (lf 990878240020267148) (lf 128657893621800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 1103503963624030216) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 6125012663782550487052) (lf 128108608413863) (lf 128108608413863)) (lf 123154362794024))) (node (node (node (lf 1368199) (lf 109960223293512) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 119860458258484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104460) (lf 1103486373450989606) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3350935) (lf 6494001593950499291158) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 954848888547082268) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 1008922877246570580) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 13959364688) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3309873) (lf 127555698163744) (lf 3309873) (lf 3309873))) (node (node (lf 10805764233) (lf 116553870114856) (lf 10805764233) (lf 10805764233)) (node (lf 1432179319744348190) (lf 1117021364139524172) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1843423) (lf 1044926382142177288) (lf 1843423) (lf 1843423)) (node (lf 3342703) (lf 7674737351848366751806) (lf 3342703) (lf 3342703))) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 14966579355) (lf 14966579355)) (node (lf 954873085387358340) (lf 111060070252556) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130307900137643) (lf 7674611223571009454092) (lf 130307900137643) (lf 130307900137643)) (lf 1008900880973791243)))) (node (node (node (node (lf 1106053) (lf 6711312395) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 8265060173910305767468) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964805) (lf 96767089967126) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911055) (lf 675621313871790100) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 14630551563) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 128658296324148) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898132620) (lf 107763951239216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 8486367050803601473564) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 981901279884902464) (lf 105564995944592) (lf 105564995944592)) (node (lf 9003002017000365523092) (lf 5682263782215928414216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522881) (lf 936838888352776228) (lf 3522881) (lf 3522881))) (node (node (lf 120407060603027) (lf 954868679756480552) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047604256) (lf 1035951066443448416) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212113) (lf 7674701293364533772296) (lf 123710025212113) (lf 123710025212113)) (node (lf 100064618266635) (lf 1071971067906162768) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 872488965) (lf 116560715931732) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 1116987273641754668) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 134702523744288) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007253) (lf 7674593213570546450452) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 15704293387) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 954863183272247350) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 13960151120) (lf 16040730831) (lf 16040730831)) (node (lf 3473693) (lf 7674593216869081333786) (lf 3473693) (lf 3473693))) (node (node (lf 46732801187861) (lf 128657491460124) (lf 46732801187861) (lf 46732801187861)) (node (lf 170427993604118) (lf 7822338331533634011208) (lf 170427993604118) (lf 170427993604118)) (node (lf 1549304248956297288) (lf 1044917586049024008) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3244369) (lf 127555698245674) (lf 3244369) (lf 3244369))) (node (node (lf 1279039888305586188) (lf 1117004865827602472) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 23891583012) (lf 5682263784414951669772) (lf 23891583012) (lf 23891583012)) (lf 94560953106443))) (node (node (node (lf 13221601413) (lf 105562176782400) (lf 13221601413) (lf 13221601413)) (node (lf 11544076420) (lf 119859652853812) (lf 11544076420) (lf 11544076420)) (node (lf 129207314800843) (lf 107763145932836) (lf 129207314800843) (lf 129207314800843)) (node (lf 1818814) (lf 6272586621870053474326) (lf 1818814) (lf 1818814))) (node (node (lf 1695889) (lf 1116978477548240924) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 119860190724168) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 134705745264708) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162411) (lf 8781442897289941483546) (lf 3162411) (lf 3162411))) (node (node (lf 1252017190627065862) (lf 918828887084204072) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015911276699) (lf 1053958874728136780) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 3391845) (lf 1071953475720118320) (lf 3391845) (lf 3391845))) (node (node (lf 4228128799) (lf 1117019159478976552) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 82472767504396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071984270166999238) (lf 7453178237092054122508) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 126452897726504))) (node (node (node (lf 9740061023700435124228) (lf 119860458774604) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 119860995194932) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301387) (lf 1103496269055787046) (lf 121510062301387) (lf 121510062301387)) (node (lf 3178761) (lf 7674593214670058078230) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 128653329858588) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 123159933567072) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 134705073340504) (lf 14295916691) (lf 14295916691)) (node (lf 3473717) (lf 6494001601647080685604) (lf 3473717) (lf 3473717))) (node (node (lf 12416458901) (lf 136347495333928) (lf 12416458901) (lf 12416458901)) (node (lf 12953575611) (lf 1008922871475208276) (lf 12953575611) (lf 12953575611)) (node (lf 14967070927) (lf 7674611221371986198536) (lf 14967070927) (lf 14967070927)) (node (lf 3457393) (lf 891820484265033796) (lf 3457393) (lf 3457393))) (node (node (lf 1318945) (lf 900822191598796844) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 1103512759985618956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129207851638955) (lf 7674638245168773726220) (lf 129207851638955) (lf 129207851638955)) (lf 128654403534859)))) (node (node (node (node (lf 1597573) (lf 15703900171) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 954857685714108460) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1103469879971020826) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696963152) (lf 6493947549655459119124) (lf 24696963152) (lf 24696963152))) (node (node (lf 80999653353768227677749252) (lf 15705260171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 1008908583326974006) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465223) (lf 1103496269726875696) (lf 5436465223) (lf 5436465223)) (node (lf 3162391) (lf 127553415872534) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 7822320292945868685340) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1008926176184107072) (lf 12550824099) (lf 12550824099)) (node (lf 14966907031) (lf 7305577260705321746440) (lf 14966907031) (lf 14966907031)) (node (lf 3162439) (lf 7674638259462424887334) (lf 3162439) (lf 3162439))) (node (node (lf 6862900449933387776138) (lf 128655745876008) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389089) (lf 1117021365481701472) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958095056) (lf 882780299661443080) (lf 123709958095056) (lf 123709958095056)) (lf 85765396856843))) (node (node (node (lf 1409392645) (lf 126456320278539) (lf 1409392645) (lf 1409392645)) (node (lf 55528357437477) (lf 100062269456436) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560226109437932765320) (lf 114359947362336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 25233924184) (lf 7231916391796985692180) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046286980976582794) (lf 1117019160754192486) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1117012566570106934) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 16443572408) (lf 14966972615) (lf 14966972615)) (node (lf 3211553) (lf 828755800259641370) (lf 3211553) (lf 3211553))) (node (node (lf 10182981059645553156100) (lf 1053965468576776220) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 105015777091735) (lf 8265096218100487585864) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 6272586614173472079880) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490133) (lf 936842186887659562) (lf 3490133) (lf 3490133))) (node (node (lf 121506572230805) (lf 128657088217128) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235342531) (lf 1103486371437723656) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231)) (lf 12483354664))) (node (node (node (lf 7231862348606289805445) (lf 128655745875975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 128655745876020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 11006574628) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3187075) (lf 8781343815899115896854) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 7822194192156302082076) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 128656283746376) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 134703462678598) (lf 114912724066449) (lf 114912724066449)) (node (lf 3326251) (lf 8191264180520473935898) (lf 3326251) (lf 3326251))) (node (node (lf 1237139) (lf 94564711235624) (lf 1237139) (lf 1237139)) (node (lf 104466155454618) (lf 128657491853388) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832803997) (lf 738665111585325064) (lf 14832803997) (lf 14832803997)) (node (lf 3539301) (lf 936857586492899398) (lf 3539301) (lf 3539301))) (node (node (lf 6375596055) (lf 864785690750517292) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1103472078054785036) (lf 117111747289283) (lf 117111747289283)) (node (lf 136904835915977) (lf 7674566187574735667212) (lf 136904835915977) (lf 136904835915977)) (lf 136347495235595))) (node (node (node (lf 9740205152083120300038) (lf 1117004865827602443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1333091880732491784) (lf 1117009263874179124) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 112713566560397) (lf 134705745018918) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293449) (lf 7453250300183650320406) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 8264961085922410414108) (lf 5436219409) (lf 5436219409)) (node (lf 35737416605737) (lf 123157785378912) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 134705745477726) (lf 14698569923) (lf 14698569923)) (node (lf 3408183) (lf 7305676355290286866468) (lf 3408183) (lf 3408183))) (node (node (lf 87970997764232) (lf 1035927976698888232) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911309487) (lf 128657088348244) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070879) (lf 7231916385199915925512) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 8191291225207982391364) (lf 3252619) (lf 3252619))) (node (node (lf 10625756950164884652048) (lf 128655344107564) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12027736546106338197510) (lf 1103473178103300116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1062978719843958954) (lf 936849886958714892) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 105562176487476)))) (node (node (node (node (lf 1204363) (lf 864791193073483830) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 119858310971436) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 111061009776666) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007267) (lf 7674539170375017906196) (lf 2007267) (lf 2007267))) (node (node (lf 95117487743109) (lf 123154362826848) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 134705745100848) (lf 6375989323) (lf 6375989323)) (node (lf 3293463) (lf 7453205266386399789082) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 20669964308) (lf 1008911876358930496) (lf 20669964308) (lf 20669964308)) (node (lf 14899789974) (lf 5682272789415183171592) (lf 14899789974) (lf 14899789974)) (node (lf 3293511) (lf 127555698212902) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 119860189790248) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 16443064362) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709823778976) (lf 891787498916200456) (lf 123709823778976) (lf 123709823778976)) (lf 918820090991050763))) (node (node (node (lf 4630683653) (lf 136351925075979) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 116560715481140) (lf 29140078338053) (lf 29140078338053)) (node (lf 1486230763086635018) (lf 134705744969760) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 136905574121656) (lf 8781442893991406600212) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 385055) (lf 102265050693660) (lf 385055) (lf 385055)) (node (lf 792728653582860428) (lf 1116992771199893558) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 134702925807678) (lf 6510223439) (lf 6510223439)) (node (lf 3211559) (lf 765696604954247194) (lf 3211559) (lf 3211559))) (node (node (lf 10537312389) (lf 1116978477548732444) (lf 10537312389) (lf 10537312389)) (node (lf 855785096552431766) (lf 128657491820616) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 999920078253867162) (lf 7453178234893030866952) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3342681) (lf 127555698294832) (lf 3342681) (lf 3342681))) (node (node (lf 121506572181645) (lf 126458467762216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1103496267042521096) (lf 1613893) (lf 1613893)) (node (lf 1612349146650951718) (lf 6493929530858903093260) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 109960223064104))) (node (node (node (lf 319495) (lf 119860189790215) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 1008916274136809524) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921869) (lf 1103478676869480486) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260675) (lf 6493992586751244533782) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 9150359765465805717532) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 112162669101132) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 1103496271471706186) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3506477) (lf 6493992592248802672672) (lf 3506477) (lf 3506477))) (node (node (lf 12282224791) (lf 100059182432296) (lf 12282224791) (lf 12282224791)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 7305658325498614562824) (lf 15101321435) (lf 15101321435)) (node (lf 3457383) (lf 114361558040656) (lf 3457383) (lf 3457383))) (node (node (lf 12819112095) (lf 119858310578220) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 96766418878476) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355080093896) (lf 1044926382410612748) (lf 136355080093896) (lf 136355080093896)) (lf 864785690750451723))) (node (node (node (lf 1138699) (lf 1008922873824018516) (lf 1138699) (lf 1138699)) (node (lf 1342097980609806346) (lf 136354072559668) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 130306155323589) (lf 1103489672254357546) (lf 130306155323589) (lf 130306155323589)) (node (lf 3244301) (lf 7231916392896497319958) (lf 3244301) (lf 3244301))) (node (node (lf 14026940557) (lf 918836589034569756) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 136355146842232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 186922882998340) (lf 5682227753418909384712) (lf 186922882998340) (lf 186922882998340)) (node (lf 3277119) (lf 7305703376888051138596) (lf 3277119) (lf 3277119))) (node (node (lf 101165808386184) (lf 112162668904488) (lf 101165808386184) (lf 101165808386184)) (node (lf 12819325087) (lf 123159932862560) (lf 12819325087) (lf 12819325087)) (node (lf 53332690018385) (lf 1044931879700398088) (lf 53332690018385) (lf 53332690018385)) (node (lf 3449251) (lf 127556502880324) (lf 3449251) (lf 3449251))) (node (node (lf 15100813471) (lf 8265006130714777223212) (lf 15100813471) (lf 15100813471)) (node (lf 13893181639) (lf 1103496267847827476) (lf 13893181639) (lf 13893181639)) (node (lf 15906480301) (lf 891789697939456012) (lf 15906480301) (lf 15906480301)) (lf 116557292929076))))))
set_option maxRecDepth 524288 in
private def p26509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d663b8875e8e531dc439447538ee21d4a39fc78d0eb11c0e38187668e7b1c0c39f47318e061cc238ac7650e791aee3b286ba8ccb1e2438a400d8cca003232fc65f0019196e32d800c8cab195400641cb81da016c82841838396060a820c06720813fae0468fea9fcb02347f24fc182123f02229c08f08a502e604480b8816b022405a426380ce098a22ac08f08a909ae033826a84cf019c133426580ce0992134c06704d10a5e0468296852302341484293811a0a4a14ac08d05293e960468fa48c7718b431d450b8c5e142a7d4c08d1f51102603484088167022405940b1811202c205bc089016d144631785108a1b18bc28645098c5e1422287c62f0a1d01f6031807c8c7f18b431f4f9b81163e6a0ccc08b0331065e04581969f77011c7dd4fc7820a3f1a828d05100dd060e04181130342060a84dc5a700551b763b886dc8e3f03bc38f5099890a165284bc5ff058103ce16780f307120bfa344c68906cd1d0608484e08e031d0438050958cf61a8e3c386a28d8b020407482a10072025a330c00d0cc21b12849c11102994246162908f81fa0c32846c02707d1422e04581e720f1422608c802aa10f10a428e508584763e8a841c1630a39420610e824aa0ff100c28e4fa7811a3e9a83ec063008e01f283dc42b00f941e60859077895a0382333c667013541d6172830c8d2b1d9434a50738e2e19ba331c05b010e198c34350718eea1c443878392a0df023416f80e088af023c22b506d81fa41aa22cc08f08b141ae03382e101c141a606780df0611001e1938006a0cf00bc04d5065819e0c32831c6730da51a1e24a805b07521a1a830c05b0d0f10541f840c5818a1a1c3398072829f016c0a7505f8196036c18446838d060312344c6890189417602d826f006601ba817c6730dc9407e0768271059a001e02d902f0e821b1412a80070006407a817c05b0cee1a7c81746ff80b6054a344c6890eca1bfa82dc0cb01b60c32811c69b0d4d196600680c52046196236ac7410da9416606f84e4a0af087c16147218e061c82333c66701890ace02682b3043e0912342c685018940960629025030504ce018805b01da06840388691026541568218392a0a703f41825051a07207d2827c05b01ca025c038904d8ce619fa3b7c0670edd09ee042827aa0970bdc1c95049820e0c32823c6d50e821a02368c08901fa0adc3685045841e167a821c77d0e1119863a08660a0830b84131503f8dde1b2e3b886caa02b031480a80708edf0b843b7503d85fa0e2a3bec77f0ef91a2e34580c48e671e2c399423d81f608f2348c6910f1219c281dc4af01c11b3e3c386ce8d831ddc36050398d7219ce3bb86728e3f017c138871ea06f01740a75031863a401680286348e3f00c4037467d8f1219f2368c04d01611af635f86978f121b42346c05f2061199e34187870cf5198e39080c50cce1a3232bc6bd0d8a195c331866f0e3e1a5a81ac68701891a5e34b8072a06703141f886870e371ddc38d50318436095a817c06f000205327e3c0471f8d1b8e04b82ff0cfa1e24371502da05a0312809d01301891a6e3bb869aa05b1a6c3bb8686a0271a2434e814c8dcf198c3734697800a0fc211ec0890376404a11cc7870d2d08d611a823d0472278a80ad0150cdd40ae1768067066a098a354c7650d5140a60b5851ca03b407435e50278f0e1af2352c7890d491c5e3c38716a04b1a94811c7890d091ad607981f5018a405435a419b8116066a810c0cb0609197606286870cba1a6c0a7501f829a01bc34b901d8f0e19ba80dc6b720331e24348424f811a093a7e9c08f1fa5405e33186c4849f0ba414a4247848e0054127419d8116047c0ce50158f0e1a0a809c04b0161404603382ed0edf0874131466b8cd61dba217c049085d403e0818308a01b022c0ce500b8686056c189833a8df718bc1ec85550a1119b633686fa8c7b18bc31e4229844e08a43154fe98ab23fa2804c62d0bae18ea19ec15b0679401e0528492a00b1dec375c78b0dd519a63be86690e120e2a801c2f50715400631683450c793ffe7ea802a8e0b1c1437ac78d0de93ff60f8838c9ff718bc27485570282142a376c6ed071a19a43844ff984a60caa7fbc05104913fd6104859e9fe70d5c1ac831705253fc62d5862a9fdf1ab47f6c77f0dd916ae01280270b553fae11682eb05253fa610380a503893f9e30f8faa9fcb0ba41484fe38bf6152c22484888e8b18cc2c384e78efa1dfc3a244dd89ba033c27342218442087c1ad4fe186de0d5a7dac3b31f693f7e04784b1076611627eec4131b413f6e38e869d8eca1a727ecc4090b8317043154fd781a603640154fd58442088c3154fd3896611627e8c4bb01c13f3e2a8848e9f9b189428d4fcb8aa2124a7e4c0c901aa084a7e3c063086601f27e2c5ff0c8d3f0e316863c9f83164c25684e49f7f0c347dec0db04253eee031810300f93ee6031843100f93ede083839b06193ed604784b108a516562ca86468b1f163c3234fb1811e0eb47d84fb3895601a421083ab081110be0318105085e01f27d8c46d0952114a7d7c5ff1f5b18847d5c5590c8d3ea62f28fa785d60a527d2c22505213e8e31a8fa18b5e3e7e3bd874f8f161d3a7cec5510c8d134e26984db01c13e6e09281989f3313b4277802a9f2f0bec30e4f9585f60a927c9c25304e93e4626184c716bd) (q (ReplayFast.packedGroup 6 0x185476e4d698e3e01c4037841f083609cc1318ef31e461a8e02a824a84ff36cc351805b04fe3d3c7438f2d1be23d34766849b05ae044404281a503a64092351cd391a0635ec6918d811ad2020c0d2811303a6017424d82d7204909fe0188def083e01c433786a304fe378475a8e73034a044c0e981849bdf37bc7428ecb1c7b04440d28e3183a6408a13fc0690d9e030474482d71b7e0864742917b1cbe0eac135c0550055030639182390d9e044481b80bf0182074c767827f0c0a086c2da826b1d51086610c829f04f536ce6898e3d1c1238ec6d98e3f1c62385c02d841f010200bc24d82d703a640528bec5a30c5545ee6df8e091cfe39440d290d6a2f30c0c2ff80a7058545de1658219053609ea1f5c4b107d540b60e6902d02a545d60f2835105d20e12187c3511fc90c1e18780cd060d45ce7f68708a2e30da41888354a2df156405781c8a2db1d3c2d7516b8aa616628b4c54f0a11459e08c8196a2cb0efc234516389d614228b0c0ff09c5457e1a48fc287d70ecc20443e187c2005c1f5515d8cd618728adc0ff016945662a4915789d6142a8aac74f0b59454e1e58468a2a313ac287514f81020214439514d89d214328a5c4e90a154526144835aa27b44f428051478a96112429e513f8a9a44fa8a2c7430b0d450e1df8508a283056c28d513f832214fa89ec7370f0618ca89dc77b0c6544e617e861ca26f0efc2d651358a4a140427f8129077e072424981ef097a1632899c4eb0a7944c60c888a389e214fa449d0430719220e0a0850a90e70bec154483785e2184a3bec77d114620dc44990f70efa228c2b188730c96178c2f68882a25f04bc0d64b9f897a165a45ac72d0dc20aaa441c085173e191a439c64b096a184c42ac2f10c9d20de2a388928fa30d7c1c647a5851217ca3bec7d110e6224c8978855106e191c310862f0c5a220c45a85250efa44a43d281910ae214fa3bec6ad0efa18ca897c837112644b61b788b38ae2193a456c28906a921ce43988ad0f4921ce459885522521abc3948873112522ce0418087106e0dbc32788930a6614c460f48ad8a9a224a439c7ed0a9621ca3e8c7d10fda44b443947ed810e020489547d1915a1cb43708081010a22cc2fe87d10fd944b62fd88b28fa30aac11b87d0a2571314233512981060204893c1f10355449639486aea247021c2508682a243022407d80e0848b0c6c0098244a23f15647f480e10112071288ec54b0a85446e02780b2a233014412550cd8212433288bc3f1222b41cc039507783c2042483b5113834e025a888c5a10be1443e2a981c8a21b00d420883f1221741cc0385109808602ca883c2e5095e184a882c08b0ad6158c07080190331440e2b7910189e214f287fc1e3023e065a87ec5371f3543ee17183089f73040c0248fb8a1f30754193814ca1ef13c42a3855f0a7943d608c81db0362065a827c2d30436413a879c0eb0076118c04d50f1832e066c092853ca1df00cc039509b8b52426a876c5570c8d43ae2b38596876b0edc1da862aa1d31c841f750e789561022872c4e90a11438e14c8246a1c3085c82e901d04a9437e085830ca1bb01940f480e0a1b70b9432650d98ace193a86bc02f0836118c038904d0131435615b8246a1a717ec2fb50d185ca0c12867c45b013143362c98212a19707b41c250c98aaa191a863c2e306190db61b680e0a18b0b8c0f690789fa307b47e850c389d21bea860c585099942fe1d283ee8d6f19f435b4fd185e23f4285ec6930cfd414614f9050a17700bc072904ea173155428550b78052092a85ac31d0dd61c1c1c550b38b0a07da3c4cfd50495120e07d8788837f03fc0df8483016542c616590a78e3e429c33750af80520f92856c66508b60f3a110c2210489408e81b902303093efe7df868e8d2b04d434a865ea14f086c85350638e3e418c13d4fd99fb201da855cfd5049942a625c83ab0811429e367827ea14b0e14178864aa1470e941f850a18bfa0b0284fc1d3022a40da84ec3ab08460f9a84cc5fb0c8d424e08e862aa0f703fc24080b4a0cf0eac1f350618bfa0b0a828c0390432413e04b9047a08e09ea1d8c3b1075e18aa15ec04d057a121c05a501f870a0bc47eec5670c953f663378fbf847240da374c32b0dea1ba23c6c7490b0d1b8e074803905421b8a3c5c29901e51e26272909909c11b8e04086e28ccf0204333478780d23f62331c49d0cc5195e03086568267044c099477f8102413a3bbc1071f7d1dc60e690928ecf01a483d414f839a053a3b2c1cd203d1d8e24b90608ebf0204833475d883e3f72039c05b00e501be02d806e80eb016c03a407180b601c203bc05b00ed095602f82548137020404d409d810202720c2c0830309061e041818687e701841f943f180c20fc204bc081012d0fbe03083ee87ef01841fb43f580c20fd212cc05f04b1097602f825c84af017c12b425b80be096a0a8c05d02a1054e02e8152829b01740a6443d810e10f221fc087087d0266040809884ff021413f427d810a09f23a8c77f0eb91be63bf86f88e971dfc3a847278f161c9a36cc78b0db11aae3c586aa8cb71ddc32d46938eee1a4a341c7870d0519563c386548e471e1c3b147118f0e1c8a387c7110e1d1bce38886f28dc31c4437046cd8e221b32359c7110d651d263a587488e6f1d2c39b472b8e961caa358c74b0d61) (ReplayFast.packedGroup 6 0x86469d409d82e605bc0b486290a3614740c281df0c92303c0a585710c4e12dc0348d0b19fa02fc08a809c848b0b8c1c242198b26108426f409d83be12dc0348d0b072e34a46968d0d1a62348468f80370226069416b84a1043234ac2c98245013a116c23084df0842349204ec099013a03a414c8d2305c60c12122c67f0cf61a4c39181350c0a13f42da8fb31a49086625080eb08be026433d8711087d02fe313862902d214740ef83970a36192425b8069030a342c0b7814b0ae233f40b9802f01ca02fc34a8219048a09f422f826b00e2107c8638e8684fb00bc7418e0b1d260b8c0d2841f1ad109ae33c87310ce219f4072802f0132067c0d282131c1e38442be841f09361332122c6290a36192412286151cf9091625e80e5064a09ac1768227048909ae14e8bf301ca00bc0d28d0704d5091625e86290a36303c13e865c8433077c0c2862902d2146c28e814b0ae202fc34a821900d212dc07086491a16189c67e8896843303940178627064a077c1cb8649096e01a46858cfd02d205bc311862905920bb417182191c12399c73981a506fa414482782451cbd086635290cd0432382c73b90a71cd91a967068e79214e39ba10cc0e5005e067c10c867f0ce601bc038827108163f04737421981ca00bc25b8099012e118414e8e751cf2108410c46958c5205a428e81df072e146c607869502d2077c314851b181e192472b86270a3a12dc0348d0b012215c467e8e5308be030417186151ca102fe0a580e5005e02440ef862902d2147428d8185064a0e5c607864902de045435280bf08be125406082ed05c621bc33886790cfa1cc404c819f042615f4266841f1b663b32437c06f00e2107c76682711d6103061cb816f0c5205a428d81df181e15c428e8069096e03842b38213038e156443740bf822a0394017862703be0e5c32484b700d2342c607857119fa387475d8ed91daa107c038866f1a860e142b38317042602fc060819f1ad30c1414c877e9a870b8c30a8ec88d4b18a40b4851b0a3a06140a5811503be0e5c60786958d4a1a52683d04d012d09167ea829904891a9625b809102de08140e3855909c6308a08ac1d3022a40dc34c86a5030d0866072802f219a164c26f819f219d052e31481690a3606141cb82191a0e052a685c08d05d20382683c1150d2a067c7184cfd9fbe3ed434bc5fb0be51a560ef85670425052e10c83970c5205a428d81850a3a05bc0b9814a8cab0bb4131414b8296077c6078bd303be01a425b837d2241052e02e832503be303c3248623070a407c16482ed05c60ba42b88213033e3fec5e9827f0c8e1a5c32a8cfd02963ad47548e171d9a3b14764808504360444018869499fb01746878d3f1a6e350c69a8d3b0222021c10d803f0d2b13f41d386948cab11ec7da414b81de017467e8e191c42388c70a8e1d1c2600d420e83a7010a086c038866f2246052c32a4cfd81de04440188cfd0e3e19c480c8d071d7204d427e8ebe9a0f03bc08890b119fb00c47588eab0d23107427e869100e1303e091834f0d0315c48064219864a077c1cb862902d2146c32481850a3a01a425b862704321a046df82e3070a03842b8834d011e225e2fc88968d231a4409a4bcf890a138a340c1690c52147403481df0a3612dc89082e3181d16462b3851a84ff16440de8212843305a40b78bf3064a05a4314851b0a3a12dc034818504320ba417682c903be0e5c324817304fe407c2b882131ff61a04369c12320191a065e786d30d012f3e67e8dbd214e36ea340c19f0c52147428d84b70c4606f432386811cf634847278031179e044c3389019026a13f473a86978756013c24383e88d0318a428e851b096e1a0401890a71c9a39c40898bcf0d2e19c25e7c03104d601c4242840b09bd1a5e34b901922ee04d472d84fd057a39a2340c6290a3a146c25b8d310d02185469546d38c52147428d84b70c4603dc0778d2b19fa06f43238681890a137c2138d2e84ff18a40b4851d00d2146c25b837d043109ae38f80711cde107c738421983be44845e741858c5205a428d851d02de05cc1cb81df064a031c06680e3021203ec08383850c920d341a78319062e09fc0c282191b8618546e2421980d2197401b826b1cf234ac74a8e5505960a740d2877f012e107433d8e8b0d9e0eac10c802b00aa398a135c03700d209f473d8d211c9e107c0d290d70efe39d415083ab04d6397213ec03705960a7413e86d30daa19cc3408d69012e069468f465d9c1e381c7068d0d083e0b2c14e802f00e219bc367827b0436098c7024185864a0614683865d1c66387c165829d1a1519760408d6f1c2a38d40e9811505a219726b7c2cb053a342c7108d0f083e00bc038866f0d9e37bc1318e129a17074c08a90370d321a5c13e4d079b6236e46d78db7010a0b2c0e981150cbb126c32e4185864a04440c28d071bd2379c6e482d10936020c0e9865c9a0f044404282cb1ade074c81b865d0d3a19d46ee8d070936342a6eec0310e3e35a41318ddc9adf374430a8dd2830b0c946f081851c7a18546a2465d80ba19720c2c037022235bc0c28d409bc302fc6f04185834a074c14e8185212a025a6f0ce3d1db63af46f082d1053a086c8314de184c63aba05fc037022235a433786cf047240dc05f81d31bde098c6f04def8c2a3b0c14e821b04f5378630a8eb29b67))) (q (q (ReplayFast.packedGroup 6 0x1ed603487b5082a106c72047b580d2018c68b840d1a291ec600e800f07cd14be297806900ca14742788fc306921f0c06b80c900ce018c007801b04961ec46b18d5704da3cca3d8c0d70192019c007801b04961ec477982731e6d1ec606b80c904de09c41868f028a5f01a4032852f0f96147a297d15f0a5e1dce1a38fc28a5f1dcc25e806900c6003c00d852f0fd210ec2eb824b0f621ed43df823b0192035c1868c468fd314bc3b980d7019201a4031800f0036092c3f48413083e354c136830d1af11fa642087fb10ca219c2c2823b063a1bac38387d985fa0e4a297c773103e213c29780d70192003c00d824b061a212a297c4fb097a18c406b80c900d2019c0328063003a003c00d88ab086a0fa4125830d0a5e20243fb858505fa3b8c777851d1f9220347d787d88a5f003c00d824b1022032406b830d092e03c43dd806900ca147400287150a5e161417e80671dc63bbc7e48faf0fd122ae3dd886180d2019428e84f110c1214e1d2910c909f018c03380c901ae0c346ad800f0036092c6a782fd0fee08ec427481f8ee618c406b80c900ce018c007801b04960c34429881f1ac9214e42584970f7603c429687150009212e034806700c6357c411cef104e63c523ddc06900ce018c209841f1abd1dce7e1811522be0d1c3b987bb103f3b742b8887a8f9f01a4032851c8f771f2c31d87bb01ae03240348065061a1f3c17e884b0a46210428e85d7103e214a3e7c0d9019201a403380651e2e13943e7851c903f16d406b80c9061a17743e782fd0fee204642787f384761e423e7c00f0036092c27d80d90192019c00c8f171dde10b4271880d1e2613f471681471f5e3b2a3e5c5710f851eee007801b0496035c064830d0f7609bc1388c468f77032406b830d00c6003c00d824b0f7635446aa8edb0f7f1efc12982fd10a51efe17e881e8f77018c1368d7b1db61ec411d87b59046094c45547b18fe6094c40847739f860d1c08a863b22be18b406b80c900c6003c00d87bf0bae0c341258fa10ee63d3c3d6c26d04de35f23b9c0d901921f1c3da87b10f9e1f2c7cf84e30ee61e462d7878d9bde0c723b9c7b51f3e20343d685ff0ee63eac3dd80d500d243343c881f11dd51dce2db86170f1a1dca7d0c06718e93d3e0318d571e1e09c47a74f9f80d2019474a8f83064e16dc7b586491f1d1efe31680d901ae0324034806700c60074007830d09ca369c7948f831e9a09c43dd87bf08220bec7ba87ad07ce0f942aa8fc49e9f035c007801b21be092c7814f37861a3c62799c30d1af93cb6375831e9dbb01a403284e90a393b6e06c80c90bae13926bfc26d1afd3b662a6819103853b3e06b80c906193b361b783a09d971f643f4c23304761fa2762c54d0c8d3b0e033806506f60c441a04ebf801e006c1254eb99c7e4512759c0d901921392002c6750e3a10541f7800500e1195e32b82569d6315340e44eaf874a103c1f74eab842e0b6c12b4ea98aae142274cc3f10186095a749c4b9081117e62d085f89d0711dc1d684529cfb14dc806468186de1a0273dc22904c539e607d81b3016139de27983bb0c5539d6169825c9ce7152c22091029ce303e403e4893912618e2737c597022a134a736c21109b2166a734c1192019398e25a85e9077611522c8cde71ad205842c84e5d80ca018c1078176901b39743e582331019397612082370f61396e8aa877a9caf13a43154e558bba18ea190c6f30641394e2a9859a9ca30dc43274e4d83be342a71fc3c922a938f63b5861c9c6b19140e281c3009602d2719c449092138c639587549c473fb418f4e218bfe02bc1614e1d8026423270cc23705ee0ab270bc74b0ed938562ae858a9c270d7c32647ab903a04bc3d54e11811e022c2a685408b2313a42c84e0f89aa167a702c08f0112008c00885fb1c0938361e585ac9c171cdc27f4e078ab2123a6f0c5471bc13816248848f09aa0f9a6f8c089011a36dc15f4def8ea61bba6eec089011637726f4c2332061379e2a7914a9bc3023c04585630a8137762a9820903891ce6047808b0a923742280c501063e1bcc39c4dd189d6150a6e2c02f00dd370e18682be9b7f02240458e991c26069c6e34dbd81120044046802104960b126ddc2c31b730344063830c9b6f0044010824a9b671dec31a4d6f9ade18d26d8c35f0c9d36be1078d689adf19b43c24d698ace16626a2c4e5091d350e047808b1a7f13c42a14d3b805e01c4826875e9a73080c1cf4d35834e06846e84d3181a2031c1844d299f4218ca690d005063d1516047808b106613c42b885449a3f0b9c11282649a1b0b84607499d936a26941e3899c99fb08ac116862a981f087413243af875e13a41f44bf38216138a182c10707360c1244bc45508b221be2a588a2893f021c24f86828e6303bc0788f008e4707941a881968e23041c352c1df01c11a56083867b83c2038232ecf3305be3d1a266cf3705be3d3221fc1df05c60e641c2427d8b663e7c31a411580ca0452135cd0b01c2022c1ad42198c3219ac3c04185a2160fba0a5c5f90bf6114a08ac0690a3d030625c864a817f125c20a911507e90276313862903be05cc0b781690a36147425b8069030a19246078d0b029602442b88cfd017e027469f8d0f1a6e351401b82d7022a030417682e31a6a34e410d80e9053a411c04d4115896e116c22f84611a82) (ReplayFast.packedGroup 6 0xf8c3498f291cba3b3c7a680ef0e3e09c4166866f0472409c75f8f0f21c2085c12b829f1f3e3e2a349c3e300b23b6c2b3840b03a6105c2088ddb1efa1f546a7864687c73b6c0e9840b0a5e21042f08e42860b3b6c297405983a61414094806300b2104c20783051b2a345c0bac40b003a003c0ba8edd07c50c16282805902520c147af840b01b2032426f817580d2019428f88650aba14bc43f85230a4e229a02cc50502520194031817700c63e846d381d300b2102c2068d971a9e43aa02cc0d500c614140ba811103a63e846d38497081a365c02c80c90426102c7fd87b080b3019c0318d6300b20e6c1cb8d7d1b220b3407b832703aa404c1a1878e89c30e4c2c687490e1911f63ea884f01b20324270847d0c8d05d66998fa102e916560e68483822240da14fc1d7206d0926821863883a7074c03482490d26102c74e8f5f1d65092634981d30a0a04a420580d9019201a400e800f1aca35b41248f4b083e3d246b38069090637b407280671e2a116c14f867120ba3afc77f429f81ca01a40328e8100ce3c5401880190cfa026404d8ebf033e06944258eff1d8e0a7c6878f2b21c21c8c1938f428493102c6b6884f0d2614140e980690492165424187bb04e20b3438f866f204e3afc67f821704ae16d42ee459580d2102c06c80c91a7a33ec7a7859509bd127e8ac83e2849309240778d650062102c034849f0f761c7c3378671047219f475f8dc11bfa107c6ff4dc1803a003c6e0845b07c9127e09480d901920074007849f1acf137c6f383e2893f127c75f884a893f11b422d80ef006201bc3378671047219f475f8d67059a37047e0849e9b8301a400d8099013606947788299053a3c24751830f1ded127e03480591c0237ec0eb849e849303bc01880690816019c032800f003639ac7488271083e3a3c03786710cfa120c6e08dd508b6026c14c82a104923982241c84f01b2120a784c06900ca3984784811121f135b634981d300d23e846b64fbf85f60e4a7d0c8411ebf164c08a4f579ee2106c7c24f4f881601a467d87d51c8d35b66b6841f083a3db26b6cf6f08363e0a6b2c39b1d9d001e0ea80069a7b33ec2408e469a4f152c2474d0f80d2006416682d905a63d0c3918f2a82eb1414094806500c605d23d0c5590f41212e6b28069109634161378efe8d271414182c12900ca018c0bb41d380d2018c2828d8303a6367a15ec1a701ce02620e9c1d309f601a403184fd1a1e364a0e9c06300d2019409480d500323d3c1828d0503a634f40cc81b302ed074e031806902523d3c1828d050192003c0e980b310ca21ea0e9c06300d20194693811103a640dc34c9019060a3414094819f026a00fc01e8d931aa60af40bb468f8aae452a15ec0c9057a018c0348bbb037b06f4323430580c601a40328d2702220c1469e81d31f7e3cda182c03700c601a40328d270222019c6af80d701aa00640cc900d033e04d43478693047219fc87c90371b1a02ec0e68351012e351c6b68299053a0c146bc4f4f80d201948ac851f0aba157c297887f90fe14a44434f37806e069409a46a7826a1a4c3534d4f803a003c2a78d4e9e6715542884ef18542026a771c21704a914162828edb8aba0452699c0691a663a7674e84171d9710547af4e9d9eb2392620f8f569c87018c7208e43082636a2723cf71083a3e1a722c411082e3dfa720c4171c81390e0318daa9c8310547c64e2f848238ae1918def9bde16ca6edc84f19911a36169868c9bab036406484e08fab036406487d49aff0b6c13790e09acf3594077806900ce3bc46ed803305421d7c826806e9acb0bd4138884a9a9f15441f14d3380d2018c6c18d870826361268ecda1081e366268dc4e922d114162828d178ace045268ac6070c99213e00e800f0c5e0f9a3eac47f09c11ed60c8831106ad141676e87b50faa14bc453840b01b20324031887f0a4e34542828d97081a213a282c7d50a5e229c43f8527077e141431c4d158faa14bc453887f0a4e1ed420587b10822105420580d9019213947ba4d1188161782680c55521c91ed63ea87b51a023b7425e852f114e01a4031801b10fe149c68887ba9a031f543da80d90192102c272806900ce018c00d8f251a023672688cd9f1a0344646808cfe8f7701a40338f270f763c9267fcf0d083e3c2a67dcf85083e3e1a3daccfb00d233fc7228edd0f6a343e20587b08a0b1dec399850499ff01a467d8e471082018c032859302ed33ee67d87d5081633fc75984151a1e3afc7154d0f80ce38bc680c26f0f8d33fe2058cfb0822105c6f387b11c8533ee0318d1d19fe102c7598cfa99ff019403181770b2633ee68d84131a311f562be87d4909f13946d347d58faa102c06c80c909ca213a455c6250a39219e6bf8d66909f131c29780631156369a3eac4c710ce105c3a287d4800f0b6400347d590ce105c42784c7081614bc06c80c900ce006c2728f2922323c3c13787d490cf131c205852f10ce22ae29485231dba221a433c0d9019201a42728f82909f131c20580d90192213c2728e4890cb15548a5484f881614bc2f0484188163aca3e5c1a70f95207e40f8e9d034a375240fc1a703423732408c4490be120362ff80af09251fee3bd87f78dd60c723f4c7e91a2233ec0d18d0e8fd31fa468081a51a651fa60d381a119fd1f2e04c90bd02691efe0058003222d)) (q (ReplayFast.packedGroup 6 0x1164254849289cf139c2c45005811e142428583ad21113fae0cc80cf004e11627d2d0f50b313e860f88f9f898e16327c5c2df052d3df62928f430c713d7e012900c89af135c0704f5789e600aa7a7d0550c653d2e0fd80e09e930dec3294f438ab21dec3c187330e9244d2281c5030e6f1cdc3aa4e138c06384a79bc4f500553cd619d8f2b83c63c2608f81989def042427247fb8ff618e2778c6ed063d3b3e29286369d8f12d4759ce7708b13a8e0978e9d83e206ba748c7370a053a3e3b586169cfb04bc73e4e8d82ba13d40934e7d83e239c618f9173072539ae1c98e61a08618d272bc0170495394e0ed83a081af006c06b82969c8f0c0c1634e458c5a191a273c4e70c7138d61ed84929c6701541634e0580ba40b248ec5230a4a24725a4c5230a4a2d226ffc1f1035135b611282e7052d33fe21385d50bb530f667f857f0b0a30f267fcc390b0633ba641c5230a4a298a002c0f10009308e27891408d03079c34040bf81e202fa60dc1e72209198e078866297cf041c6b64bd3897a33fa0e9c5fd03a52f3e0898f36973f00e477848b59c8a391a440c54b1c6521c63178e56907703fc5e7480d840a45aa13fc1e104fd1c4617187108fdb00dc889477f81d6435a3b8c02f0efd119e2a68466887b125421e469383ce1a4a15ec03705791d9e2ac880c8ebf1544702474b8a9a44c23a3c05d0ee11cb608187668e5703943af45b78b6e1df2092c1e702491b860218e708d67079c87e41bf809606fa32bc5eb1fd5166e1738fa4847b179c23d82b5047a02d400a80170526037c22a44698b6e195a233c1910a810a9e0c8853f0c520d6a11ec0cd019e0a4c014845483630a9c2cd81b1047a1ca439686b3112a11a43d38b9f0e8e1574438845b01060204262858b03de1d2c2338bd31c6a03fc61144698c8a020c04081ad025204bc8ab8884855713142c3423d912a39ac43841b18b360a9c4388087010202142fe823d0fca223c0d8824107960aac3708468847b0a9c2cd8e8d0bfa1cac438845b010e0204042853908ce320c5f3823d016e39f407d80fd06a20e820d8c5fd010202143f2888f10fa090445a81b08dc31b84396446790e206442b18e7d0fda220211ec645054e21c42cd872b0102021c3f6888108ce12f482241b1810e02044388467097a11a41df87ed110217f43228083010a167c288916903c208f427581b11b9e179c6e4472b90e23984395883b0bfa306c4408645010e02047468e5308d20efc0f390fd0ac637fc0cc83cb0232143c43e4e538e5a1b848a78e5298371fb439686b30dc244a48a7879490771cac73088710f4e22542b18e8e8e571cac3a5c5fd0106020404288951076064460d82b517a51cae73088710e961fbc8a786df0e562254735c7ed173d1d2e730874b229e3a343f281911cd51d2e43886db0dbe1d2c39587ed1102158c3f2888f048216ba746c083010e021460f85e71835398643888590bfa3a4436f872b0fda211c5cfc5631101166e1538e611d1a166c4388645010e020473e87ed08ce2e7c4404e7d8e5a1b8473e4e8d9d1a021c042864b0bc617946414e91810202143ef8e5d10a13a3643887a710b23a34747c8810fda44948944e8d90e2191404180870102165c2cc84bd03de119c89281aa8b371914898887108b63a3444088950c8a020c0438081010a3a3c25e859b0c96178c2f28de503663aea747c64b0bfa01fc0418087010202142f185e50c1a182c79a8de51d76456c07f8189001e0382746c87108b615f426288950c9617940438081010a178c3058f3522c23792730c2a710e2398444087ed0e5a1b8473a8e7d9cd617f441d4e7586de193a735c081010a20d472e87dc9cc3191410785989cbb090415548a18fd617f4457488190e219140438081010a22942fe87e71142090415586db0dbe3fb43958469077e0f2c4408e5d0a1e04a41914e5d89d62232729c5630fc9390e1048e529bff390c45048719bfe21c42fd88ae9c87158c4474dff9c8237fc2fe85ff10e93906042808104820aac700c6db1fda0c726ffc7e10bf61fba6fec23b0b5d0a9e15388170bfa1f6c17c87b2854f1ecc40b85fd054e1f6c40786db046e1d2c2d742a7810202141534dfb89d645a2153c5fd0fb6203c11b82a69bdb0dc43264ddb846e16ba6eac2e104d137060128013049535b61cd82129acf087413340c381860fd20a5c14b0be5359607786569a9f0e941f947bf81fe02da32bc7bf0cad34f610d8e749a6713c42b885189a5b15c44514d0f80a2051a682c54f0a1533fe20a8f5699f7040c186475d99f636a43ae8daa99f7390467d499b87960f244cd48a796f60f2c5b24125824a39f212ac21705b2095243fc0f92211213e275853e9097079c8b348418c560ec4411c5a5005510f61d3845d08791f562e18e928a77049429d900c8f7707941a882e9066e047c1c2900d09e21a0428c41b183623e6a2c7c82304e23412282c5fb0b4e111c2f8447d88fa1414468823b11b51416119823711d911f645d88cb048222f20e9c289058105d672d863480b3019402c81d30a0a05d420b840b082a3a54208847d1d1905d603280630252102c6968413081e34ac69287d502ea045403280631752163a3d8c55903911e3e2aa850e8e471d242c6471f8cd218e2349c53903310f8e310852080b3141408881d30252019c02c8417082a) (ReplayFast.packedGroup 6 0x48c645a8daa867718a419d4127a35e00ac09c818d09ea049a908c0f90169443e065820124612a862a68aa0954f153455351038412443a550d2110a86440c0f380e094c72a845314d4389d613bc80641db83b64032553cd43154e00aa91bc02b031a46ca093c157024d48d62af88a2a467022c046835a9ebf3d7c1485231a01a0712915c08f24552cc60f68356831f063c598522f85be0b942f9502181b64082916c1e5201948ae1d6802aa453114c259851ea437486c568852715cd486e292921aa37f0ba414b43b98772114a550d1bf0a522a82376c6ed06390cf60ad833d0676489e1768264836706cc0da817ea44b12dc20451c586820d2a222c44509112a9e2a684f9031e2a9c7ebd1c50a852a9e2a692110a7e11540c78fd6954b062c29f4aa195422a942928aa6a44700cc05f5221a42618aa90fc03100e148761198274a43714a4566521983da147a90bc3330a39484e1899212a0f7013c83d4a09941228a42918a1a82ab05540bb521589e24842909c3150055137e25684dea1270bbc1324e0789ea0c543154ab1815e381a19fc15b067d298e5318ab087630c6c1d8411b8236424a7a5c2011e9548462a6853c877b13cc1de41218c56048428e520f9392094c5ca51dba3b6186a598c4f90a7d0db626384c516610dae1b5836ca41b06241ac401d801e0074031806907d210d2905c80d003511c62388646a41306442a1520794620904548520586f6436285ec241217920362b3880ca4070dbc86c520186fe06241ab51a586fa46941aa51ff89b2134407051fd848240c2411c62b0b47168c41151f783220d5a347c3d70a1d006e8fb868f003547de0a0801aa3c7015485551bb89e645f200dd1e30e962e043a58a2123ee006c29291bb23f709043fd401b8e96006c5c651f98af2192a8fbc74b16d547d60a4907ea3e715743018652a3e3468c0704b3387960f2459951efa2460c7200dc74b00362e028f3c7570e9e1c3c3b591d90715477e05587b0a2f708ec8bd4eb984821e42149c5231d71006e8af801b23be46ec8f78293170e28841208b3f098e3e5c8b6d16d0ed50a4e3168fab0ab206448f38629052644741ac847b06be07140e381ef02523bc28f7c74b163541c6838861ca3db0bec7cb91dda3b60e2a8ddc74b14f93ae62638eb89d1f38fc7474293862e0d34149401ba3be006c0c891dc803718ec7e185590e96006a8bfc2530b75429e32684d78976193a00dd1eb003618a418b83190a3a01a421383fb08463f7c2458089015600aa1fcc3f90779006e2ac91bb22fe0d6c1ab801b05d20dfc26b90a6a3d705940b481c2a3d30f648d051e78ab2479c8dd917f06b60d5c00d82e906fe429a8f3c5750882150226bc57907fe147a267c4cf09ad47961ff8612a3c71d2c5c351e184821e326e8c557032237428efc62d0c02191c2a691dd938229f43f98b86852719341758292a3b719ac385430b97e6042c06f830aa3b30d7c8c7864ca3af180c2ae864aa3ab0bec17c898ea3a713cc1fd83bca3a30bec17c899088af12cc22b51cf89e618aa8e6c4a908ad472e17e8952a393013c0e3463f868e18fa8e3c33506a91da617d86188e7f1cfc3b44993932627fc17e895493270bec17c89928e8b13143a24ff386de3fca8e2c4b308a9470e3c087590b751cd625e855d0b0d13062ae864e88cb148c1e284c109fe11943948734a383056c1a04b0596020f14582474b8ae21d2a641c22f206129de17d8668854b0be41524a639576148c5534a5f85ee0e2a52dca5b14c62a1c2918a7694b7297c641852914b5297e52f852714e146fe556852715493516044808f018e034c6a251bda35e0d528aed15d0f0146ee045802122fd46e622b91b7896612d432551b5898a185a8d9c35706b202348d751b1811602341ac51af862e0c6401551ad811602240e34ff386b202347f951ab86de0e7a8d4c4c71f2d405680a8490a34f0bec1c54ff386de3fcc1ac91a585d6193280dc3550cae18aa0fbc135203607da8d1c207074144360a0910ca343155c87250a7a14e03828cfc35f0ca14676188837b06ad466e188837b06a94666097831ea32f04bc748ce91063d4656119831ca3271c1c1c9519185f639c28c7c6030c31210601583171081458e2a49162a31b13a428c518b85f6090485a518983e216228c3c1292295461609491589c47388c3565183848208ec4aa45a58b4a18aa8c0c241047625728bfc35b06ae0ba4149517b8482254a8b5c1f11cd5456e3138354a2af0c44438514f825206b28a2c23712c944d602983e4a26304a418f5125812a449a891c23313890dde188837706a9445e2a484eb00aa014428750958482435a334c6690c690d76188835c9c170bd484a47559c161d5288ac2410476252a803c559200d444e0dc82c4a21b080c0e4510b8a4644261e484fea20b01541f350f98796455287ac0250525438630f85cea1af08cc4da50cf86fe193a866c73f0ef1431e0f787d0a0070d7c80150bd84762542858c4f10a31418e0c89062a14f029410081c4a12b07bc1c9508d880614623c6c78d0b614226120831c854f153415350638a7e41763108646a0ab0c441b48356a0a31494827c12f2279411e02680b286430c843ab48f78a4a23da822c5252279410e2548596a05b12a422a4e919d221bc2812c37b0c9d408e1d984b108a93fae0658feaa02b)))) (q (q (ReplayFast.packedGroup 6 0x7ac2be80650816136c954852b0e2a19d401e8c3f179200c4214c0ed00e100f630f862d0bb600f41d0906b05ca175201ec61f0c5a39bc1768cfe806f190c310803709fa00f42148cb7199e05ac2178c150b3e33ac2ca81cd0d361ae4859819f03ee109428e4429806e13f43108135085610c48148ca683ef18b43178a5b025e247449c8527123100f63178621185e30fc618816b0092427428e40378c5a188401b8c2f187e05ac28e842b0bc100de01e8037259a16140fb816b196e32b4219813483ef4b342c286210a3a146c0fb86e1026a2fb46758c1501ce041426f811108b612320fbc42b085233aa09ac62d0bc100de39681f718b231240b58c090222165434c86a120321cf439d86e117ae00dc0d381348e77102c219852b0b0a314a0fbc6211d5e102c0fb8cb702d630542ca86a10e7a14ac2c2908719d507de75780470496087c1238fc703ee1cea757c0470496087c12386410dc23eec161473b881610c4969816b194e32b46548585092e14ac75787170e754b4e310851c8e5b18846178c3f184e05ac12380470496087c28e81f78c8210ac39686e1058500f6321857d0b3e00f40fb8c3f1f8e309a0fbc10525aa41f4370807d18922f5c016816b01ce069c0fb8c08807b190c2cf857d0c5a00f496992d50dc2178465b8bed02d6039c0d381f718294b5620584330a5632dc39d816b0472165460a52d38c5a30fc21985e0a5a308ec50b52cf846e2772966c62f16de26cc11d8a70a597064482a52c98806176a963c23b0f1947c692291f0a58b41cc1f752c38c8643647ee90eb1ad20bc49559240a5830a248b84e6f8c863f441788e6ea57f43647ee90eb1ad20dcc1ba9240a57b333c02a92aca5770b6c1668ca299d3085c59bc2cd04ad246659b812f123130f661e8ce918691c4e38b871299d316042c28ce888ef11dc1f4529f887210ec94f92b98902446a95bc421084e333a444c62d111224fa95acbc908462ee2241c1d509054ace65b8423194d4ac607881848ad307fc2b48598a49f4aac9538621249e0382957c62d0c5e296c504824116932de45a48b929687149c9574b3996862d2459c52af8a522dba956c62f20cd4aae31081e103ba146a954d2a70c8616642cf856909a5222631789270a4a24ca3d5c1290c8618b431791ad0f562222952c62325494a9e31087cea54b48cc2a252a392d604bc46452a1897614627a5c6431e96038407e81c8a53f03fc07c843a89b7190c26d929d841a167a2e8c5d10baa100c2f0529b8bfa16842f9503fa07e487291ec36f214e193c91e864ca5330d4c359901aa47b48f48d552978b42181c2f950ed8c5e43b294ad25f0ba9447688e9293909614f2948ce13071545568aa913a9e170a141ad4d559aaa105c785461b8c06186a857c015215d49ee93d914aa51f181c6f6523b897648ea946c6070c953c6e22484669e0b15ec3274b3183ce2cc277ac4f10771219e77a88671ab13bd677a827104de3c1277acef504e63c6a945c2fd12a11b8e1c482cf0dc54a2632281c4a50f087488c528589d24a0e0ad851ca50318bc2a48646a18b192c862864c83ef04440e681f6a423151c2a981988087010c908527f93ea275411d8948a4fb05948a5514189d2450293dc0530a11048e2fe828906b20d5431381230d2617da93cc5570a1d49de32181c288d312942344f3f81ca01ca26bc4d70c25389617582969c373c1c79f826d1e3d305e91c864e97ab165c084859897a32f5460b81a717a12f560d281a117a936d66da8e250346386a93ac9cd12de09044ae5273846608dc54646b78d6e28dc11989ec8d6f08ec11b89d2857b039c0d382bd0d6e07e2938c03300e149be01183e4812f00bc04b526d99fa0a42878c1e506a243c2935ccfd1fc940be81782fea4d318c42f052678cea1c542955265875212741f852638a9e167a930c01324c1372604280831b91498601383e4876300a401383b0813300e404c50b381ea42ca92fc22505ce098a92ec4e90a35430620990c0a4b7129c24d858680bb017402f832ea4b3112488e525785de09a2821c561208614f292ac5491a59494e2598452a4a3114429e516189ea1472239c47322c148562b892149acb0b346b2524fa0ee12ac28c4725851a0a0400d46d58daa1c92926c1b50331031602d80c4845308a413341d783ae120a1f7c49d07520fba14ac295052208b42f8469180621a42427c549109d3a3e2638e8e83eb073c0fa524b81de01ca81cc5a10f493fbe18f8fef035103de07b839283eb03b40fa903900e1227e2088f7889cf14942734809845e16ba290c06900ca13c42b885208f8f1f1c40487f3113d49263d2828922b51e962fe87a4a48f18a428e46618b9a424a12ac2170cc20952002c497000948d62a88e0ea413153490448838aae220a5cfc0e9173d22062fd888084ff03ec13f47ed81ce1fb2809c5472469063e2a6818e8f970174809448d806e1f2a245c48d0c8a122a361c4fd07a1061620d803500e1053e3618675000701bc00182568003001420a869d029e00240008184a48b0c0c18080e08b23153c2c848558ace1672381c8550c9518163818604a4871844326515da2ba18d2883d1070ca14906084903aa47f193417591a506b2048c0cc4441888214f291ec39d24770b9434a523986ea0dcc07042af855e0d62723c0a31c8d1246044808f0921) (q (ReplayFast.packedGroup 6 0x4a4321862d0c5e00dc0bf817700ca10bc27e8131000a15f42cc81eb02b60d2c95283870a2e00f409a8c3f199e0f8422d873b057a2fb201ec6430b3e1664256840b09b6134c0fa82c905c200f41728c3f1792336c63b8cf901da11a2002c129006e05dc0ad842f000a04c4197862d0c5e296c11784fd025200dc0bb806502fe1904310834b254a04cc95b81590a3212b492283a105820b1c07f8d0a826704a401b8177254a18b40bf834b085e0014098832f0c5e296c27e80650c8604cc95a82b70396072493b916f015225ac0f1827307fe0fec92283e9191904ce21780050c4204cc29285190ae229e2099c62d000a18bc52d8037087604a40bb92a502fe0d2c2178131065e102c11784fd00ca2a1c4b7832902ae05641378273026616146158c29060209a42da836a826718b41a58641186a325c6378133072a497c61086f705890dae2c280f1097e30cc938907307e90cbe316827d0a4a2a344b7823713cd09f64b58a81046e2782098c005085e13f4094803702ee18b4317815b0262091c6138c59189a09f452d842d18a616145438175150109f6321859f085a04d2098c42f09fa04a401b817700ca05fc321862d06964a94098859f0b3212b40f592450a2e190c2cc81eb00ca18bc0fa8135199e31640fcc055216e0f9a0fac761074104c6094803702ee18b40bf8005085e13f43178a5b026207d40fc8a8704fa2a020fcc19f025205dc952862d02fe0d2c27e80650c821884292815702b214640fc8bd11e1215bc92283a10f760b0a0fcc62d12de067c94f8329065e3134368804d0496323410e81f8865f18b44b7819f009e10b41978c270da2092c615821d04e230a2197c19f0c3e18b432081a10b0a30846298693056617dc5494329975a2ee42c2842d177d07d627e862d03ea23ac29288f083eb4a94316834b0252190c31781c924ee45bc05180a903ea00c45dc8baf216e0fa2098c62d000a18bc52d8129006e05fc1a58387085e13f40bb8643256a00c415b819f0262072215bc005025200dc0bb842f09fa18b43178a5b256e072c51a83ed254a05fc1a5806502924a8c0ac83ff0806491454183a104a60d7c2de866d0651072e28b8c3c826318bc8b780a90a2e0fec1f481ca800b10bc27e8129006e05dc0bf86430c5a18bc097813111ee0d2c9528387065e072493b836b09be00148b780a3015207d428b81cb07560fa20e5cc4d199a30c45dc82b704960744646821d039607e61388c6883eb0194310851903ea31346188bb919860acc15b824b01da31fc1d08c8d043a105c1658fd118d21cf466841f5870e18bc32083e907c200a4205824b03ea0e543dd82c0800b18bc1238baf184e316462680ed20f6013c629909d0b0a31440fc86bb0009137e0bb927703c6047c32181c9254a18b40bf834b00ca187c310856507421bdc3408525255e1cb428c88891e9641b416482e50baa137c2ed907b0875222630f86410ade12cc25d900d0be2006a396c5170e591bde32186230c4249141588355201a15bc29e84b10a31159611781e30c5a0d2c0328621072a159428c872d01821bda396c6810a4a30f495b92ae8def19047238d0b05811a068c191231449159608f868089bf30c46348cd11772330c076841708d309bc234436b823e4a94316834b00ca190c2cf859909be03fc2b2855f06d648b2197c8f70e5a04a401b8177254a18b40bf834b085e0194321832f257e04bc37b888904764a8a37bc62d0afa1494444823b119d0cbe094817702b24a94316817f069604c40978065029223242918525123a1fdc37b862d119e0e1c30f8621065a0cbc1af825104a60e840fa891912812326097812902ee05240bf8939126a35bc464832d06be137a49cd2a50c5a0d2c0328643257e24e249ac12902ee0564316817f06960e1c9528131025e01940a4861f0c42149c6b7832d065e0d7c12882530742137c0fa893503ee246612384030baa4a8492248f7825200dc0ad81768e77190c316859f1c1e12042f08cce88d711ac71885b28e5b10bc01b862d025205fc1a58387026204bc0bb86430c5e1cec1d0891909be298c39689731572102c47b44df8c5a0d2c1d0815902ae4a9403286430c3e188c2cf8599021615942af9079248a41bc83582e50ba20d5426f900d23d611f248cc6430c5a15f429185250e5a25e455f88f7839208ec86a81f5975e309c0fa8c4a8e7704a40bb81570c5a05fc1a5812f09fa1cea3b0c6430b32167c256840b09b64aa47e882c9007a0bb461f8bc919b631dc67c8c9f01da1cf613884688e77190c316862f0c4236bc1b78a630e5a49dc3408519256e30f454b472d91ee23ea217c129006e05dc317842f0e5a056c6998aaa8e5b10bc396862d0c5e34cc5b6472d825200dc0bb83250c5a05fc1a5842f029218d43c087790cd61bd4197832d06be1cb234cc6990c5e4b444a8472d87420bd4128861f17461ae48c785d48d7318b42ed46998c5e425226fc62d248a091c2ed8c58885f10bc094803702ee0524316862f09be056c34c8b73155a35bc6d8832c8cdb19b43b046998c5a30f434c8595187d1a6661e862d0b0233dc2cac4270bc1137e0948037091b145c0bb442f825200dc0bb86430b3215f43168517085e178401b8c3f1792336c01880ed082e499c038442f825200dc0bb815b254a18b40bf834b0c86166428b859f095a) (ReplayFast.packedGroup 6 0x1864851c76b0e9e37f44ee5093a126149450a90930a4a428c4fd85711cea27ca851d0930a4a246431a87810f0a19ac38786190c3a285430185850ae2467c1c8509583e241c2849d09512320c1c6448a2318460d2a843c23b20b3091c6234919a0b2421c2be90931232149484aca23225a27e2849d0590a4a421c17e895c984715c46114e158c06185470a8652a10f41ac17e86f392ae25143c890870eae1bcc18f8949025e45ec3a588baa10f38344a7895b22f641ee2b884f1228d41ae8af8a0120d6252a837c76d20db1d448bf506ba2be1fcc4eb5059a51627ec8af902ea077180c326502f942e286c4a8908513b928262be840b0a4614a4504915f13f64a2c29184c713ba254450b823b063a187433586eea03b09043fb4001892e000280cc4eb089244742874fdf8b8a495a7e5c56b1f8f183c3254d3b873e0e7491d864c933b12cc69d499b933626744d549a185da432a4cec99d13360f144d0499b933626727abc0fb016d1166249854b08b2122a78fc3431a713c26852864e9e0f071402581c29def014402681c6823b04747ab4e838bfa391269fd2931a7d39be08c81989c63012c0594e0f8bee0b1425a8e82902317ec4084e0186a204926dac5fd05120b126d8ca7b12d2376c4ef411fa0aa45c41b4811f1a3e0d026d7c3df0f1d367e8ee86189adf17fc1634d3b875a116233dc08f096619ea688c4d51f9533fe84985f2999b104420d8d9e996b16842ec4c638b4e473a625ce0105450f661ec8f32987b17f414485f6986b11248694ab181fe02c2341c5ff1561126624c81d90d051a9617886a48dc7046492641a7834e1b8a618c63b069527fe01a841b13fd308629981988d9f00cc13980730cde1b3c8bb476fa4be1dbc1624c1da58a01ca099c13314bf00cc52f4c09892e10348514bd18b86176249cc3ab12712f3e2fe82c6952f042c54b4b738b9218aa55fc4b50bd2225a555c49b05ba40d2552c27124952a5e172903a85af0b5c13d41e983d248621fac6a10e420fd2541c2ef0972184a531c6c70e42353a52fd01d00e5172e2e5862a94b7018c08180e0946b407412d49ff81e201ca4bcc4a507e925ce29c8fde9273108c3ea493594be45cc8ca44118822365c20a8f74882310342088da6923b18d486685bc92272c54489812f14b124664fd89ff0a4a280a47bc54d154923ae2ac848891932ee423b8bbc9113058c3b0c76119611f2e08887ca85ab021416a481f839a054a3ddc05507d11dc60728d3a88ef013c31783ad08ed1d860028bfa8e7b0014678473b97861cb60028ba68e5718b41a58bb48e2b18b41a58cb68def013c95646d1875a0f9a34ccf071e3e09bc6c4469386b607941aa469183ce14cc0cd45f98c560d342fb457f845e074a2b7c963222a26522b2c415081a366203ec04900f914b600a802907cd14ae262858c89bf0224046906085ab0b543e544838112007c008808b028e05bc0e2446986e2436221dc5ff1f5510be047808d0bf10fde40f8db487df0234045837b06b90dae1d4849d07ed0cbe01480270635035e16282c701ae41ba158c2b105c60d6c0f280e086530ca414291bc865300ac0ca91b2857b0a240e982b7858a096607e80b284030d4c31541f78ae2192a0fac12b063d07ae3178c8d213a3242004cbc9001233aa0e5d04d0e55054620a841b02a106ce22185f082a34af466d4009882a336a002d2a70252188400481cb000a05ec65b803788561472002c1cb001200dc00281290c420544955851d07fe06ca0eec3ff0a3905460a881cb001218b431092c90a39056607880ef192d0546002817302b200243168bc9182a327c018811101de05420e5c005007a05cc09a81cb179106ce3218be7020e46b40d941cb80620014004862d006e00f40ac8c150222072c67580f102a301c43378239090605446608325072e0d2a0e5c6210a36147425b8ef68367188c3168711073641ac8e24159801200dc00286210816147428d84b7007a05cc0f58bc9083e3bdc675413782220542099c21704de096201ec62d0bc232da004c00502d232dc0f5800502d2059c5da8031196e002465680f100e219bc33a87170e2a00f41df84fd0a5615fc65a81330a2e10d2099c62d0bbe145c2da8d4f195100f6002816902ce2ed4018813300130014004820302d232dc01b803d09fa07dc2168ca6807b0014004820b02d2059c5da80310c5e4a94927803d048e312434c8967259e29ca01ec2c9070e0a64180839d190e0bb40778c6300e209c48174009a54a00140b48167176a00c465b8037007a08040e581eb026e32b4078800902b104de002816902ce32dc5da81eb039608040ee80370c3e18b492780df03ea002407280ef17c2321c172906d19fe1392004c19f000a05a40b38bb500621a440388009022619c433a8c1d0cca406438a81b307a204dc2968be123fa1dc20fac62d194e10b42f041eb8c5a34420e5c005040205a40b38bb5006232dc01b862d09fa34440acccb702b204ce65680f100e219bc38b8cb70c5a04cc2f04159994e493c2169058807b00140b48167176a00c465b81dd006e18b410980e301f604245f08cad083e01c433786710cea1c5c80c8715007a13f40fb8133a56632a424b83f5026316d42ed403d800a05a40b38bb5083e2f3c2958c1d0afe3cac65a85390a2e32ac1f78ca8806f4a9c95292c2800b))) (q (q (ReplayFast.packedGroup 6 0x20e2064c065003a39b2034c0d5003214840cc811500d201949238fe0803b00741018114803b0ebc41e8d1701b203249538a8f09c600721d7c115075e3b341b7864d0c061f3e17a8218875f345c06c80d500d201940318019001e1484953851d201a191c0e2883b086a121c1d747378e6e16b23dbc54922a105f67708d4d04de3b9208ac11502fa0d1c3db8ec310791ede42287b705fa18d43c2870f02fa019c03287cf07151ede0be8ec30f6d1ffe3a78dfc8f9f0d7c1a086290f9d14be0578d6e82fb14bc1a5811482f7479c2d74115910e05f40bd81151b4204a469087fe82fb0354064806500c636840be81410425221e76e904482f704547e1888700c601940be8da1028216447e4411580ca018c08a812902f541160328063224504567e181150a42226208ac115208a159c3e3512382fa081473648458a422112297cedb1a2e14ba88ec06900ce43fe2d086070ba940ce4088625228d3e1e1398d629c4f014c8e44dcf8bfa45243118646913f48e437945658aca36a444f8f849b43018c032817a97a717c42fb82eb24d915965e985651b4135b626384c515951cfe39f86188e27418c28e42bf857e2f3c6b6427d8d0209f20d2c713034a068c7134713979a06846eb43cf9efe3e1c2068f8c8077118c01d840d074a302438983ce82a743fc0a945358102021c6e743b98a6a12cc1dc43f587ea40da7edcfdb103d0b5608882d49d0f153c2884e859f32143a550c3a500c2129481943d19542143201fc4fd007e0f42361c03f074a1b0a72cce851cb21614743511789f2445a79bd07f09e63cda88bc4f7005534462ff8d10829b07340a6495d92ba0bec4cc50ff894a0fd216ac1d505a943ae0b88f60a1ab011c84050d1a1be037c42550cf987a12d43d250cd809a092a2bfc2f50afd09ee10d82d304f543262fe85a9050e17ca254c073095200c45e65061851241826b2c4151ac942de2d385a915411cd67f18735228d42ae31790c89f9b0dbc1aa48ab91563f3284ec4f10a35424e326923b0c9d421e0e081c90a9a48b2222c3d30889212e08584e48d23049442586910a1541f60f3819aa0c70eac0608408a087131430e501385fa45aa7ffc4e922964a1455083ab0a113fd62ae91889f4b045c28d4f838c0e4442080c10120f93dbe53c852514dd3db6008926e892b07c43ec40eb81d61252124c2490fb13cfe1a581789de3159c3278d6903be3c22736c00f0032018c73648aba44a22aa753c055213939b60a3817a9b8b03946e2449588be12543334e4f83be3c12549c64f21d62a4c6b441a9825e388c0d44bc5978a379a69bceb51d363a9c72787651a6d372654088ed03e2294a483c90700d5364e0f8812f1de1241e483812f15d5228e2788571114533365749199120930ee76e8aa09843446c15f48a3914643fc28d4bc5a026157c7d240c18af2030255fc4c709862d4a550c13b028600aa549c1091f052a3e4fd9092823f0c5408f43bb87762afa37fc1cd0dfd2a2e95392c2950b151c8214a0982162822541c5cd150529d608590d08d1f155434744a9805e3cfa239c4a908e529862a88e6c94af152489941e3810237220cec1e3033923be07f92b8902f0df491f481589e22a82222c54b0889204e2bb90ce8b7b1534831458981f6446a14ec0511ffd025e14e80968933079468541b783ce04640db8c20882314e47e9438f871e104420b8413081e36521c7c38f0932107420c8d9c89333db420f8d92871f33347b7413d828a04f42d1426985da09a20c2c3cb0a4a4552035d087152620545428a8b14ea149453e8a47227a04a44778c3b1fea295c40a8a85210e2a4c5458a750a4a18cc0358a8f227a291c3c1874914fa04a4477877b0e6613fc2c684c714c2132c2c48813102e12f41df86330f0a1c3c3c08759215610d45e283ed030a16f42dc866f05b6185424c838e80d7421c5498815150a2a2c53a8525227a291c31987830e9229f409488ef0ef61ccc27f858d0b6a01ac61d8bc5215705cc65948ef9fea295c40a8a8503de07c476c88ee89c307c42704a8b951629f4852c5710a9234cc8119132951713a48438a93102a2a1486189d314c214a454550a385ea12f430e4391872218f2849c43b0035421e53e863b0ae234cc0fb8703097241be2e186128a6f18a473a85371fc141ae327908d0a320dcc8f24ff594fa44b45234fdf8dba0ab2035ca8f0836298425e806b077e100c21a4a8b877e45545454fab82860f742864f35a33a0c441bd8f34902b159c40a4219843218d269dc5531fe920668378616902b193c40c88151a762f542cc85970c963e0e25786a49a77151c53e4ccd999a3e0a68ad117215528ae2b1864a835304bc0d44a09895e1392503c5770c9527b64ec80e10aee305a4ecc5750c16192a47bcaa1089e03842b9c57311ed274e2aa8508929b34cc0fb893922c524661b78d14864308ec1908dfc8de734ec327439189d2452c284805307ca0eac0b2851c8453282448c909307221bcc114894d22be0c1c8358fc3068e28ac4f6825313a60e2c382832a93a70d7c3268fdf18c125362eb8a0684533f0c1a483070452175c4a6908713b108a67e183490de60c1c316908713ca0d1c4e98253045127ee2fd8faa845331844ef84f104510e4648c8a1712a24294301864d06be428c30e858513ba37f43ab870f072227cc1b789faa14b) (ReplayFast.packedGroup 6 0x1554276882718760f7c2884d15858243341614ad389d63452269cfcb15a6134a60bce51097637b208ac3430229157e2af90b089a715a42698c168f6b0dec3da4d6d89762a52308c6110c1e03826b4c2fb1e9d1bce1b886f29a2b18bc68a46d18d061d9c02a86d09a9b11442f84d3985863f548664d178622079c1ab4d0b9e560d02657c36f1ca237b494c917099430efc63cc12922991bce1a186f2986b135c3264c2d8bf642aa60bd29d01c1208e2748822978b153c5e24be7819a3ef25a3c6070ca511860c489ee88bf15e4070439987322a8a22ec461168e117c22e8df2968f3d442318df488c337dc7ae84611ea52cfe2a289a2967b15e47e3406780ce071a59dd2150bc607da581d22d1e0a4032580d0a30ecd2b6618e831f045e2b5e0948ad095ab155c1c84ad38702490a37cc4490df12b468b78e0b0a5d2b3e84882c0959b178467840b781fa02da007c00f1d09227e007889e87a3003c1e84acb801e3cda560c00f216d2a9e0078ffe853b003c14e4aa3801e424a09ec00f027923de00788f68933003c24c49ed801e27b2379c00f0de519ee007867a823b003c08e45a3801e168a411c00f10452a5e0078a968d4b003c35242b1801e0ac254ac00f23e10ca600783289527003c9104a75801e3d2a51dc00f182d28ae00790c4940b003c8de49ef801e49124d1c00f2471267e0078aa692fb003c91b4127801e049a40ac00f10292466007922a922b003c8ff48fd801e484a267c00f099d226600791ae910f003c8d94841801e2102441c00f200921ee0078e4c8d2b003c34a486b801e342a135c00f04d51c46007871090c3003c890485f801e447a422c00f20ed20f60078fd09077003c8454839801e41e2070c00f01c1134e00784d28057003c0154827801e3e62401c2fd20851f1e2a88685801e1a12153c563054d1f0e1d787a48f433f144fd920a8edb0f2c48a475b8ae239423a8c00f1f96305a102c2050b3d1d162ac80a5221d1c2614b8e2505d2193237cc5fb1f051a2687c913a8d0b159c5498fdc8bf30a248ad8c3c8bd3003c0c88dd108a246ca2f3c00f248229d461645bda45e414a290c52106a24962290c5fb089219242fa40d9a28e3c6c31280d480cb01940358b4701b2019458189a3099737f4258c2fd23cd0ede2a58fc481ab152c2248c3521e21502032c0650ae212c4321864500ca035494684f11a6607dc32783eb1d260edc2fc44b180ca13c42b88d330a7a0ecc258928d081112fe007911724a200aa064c5470191119e2a385630c4a14f42f48a2a854f119c2de85e7054d11e631583af801e426a064c00f0ac6378406443458a8e35a2195c57121390266303903880cb019431d80d916020ebc032862d0c96026459f80d505ea0bec50285fd05121e9432390610bea169c23c92528133148459d80d916020ebc326835f07160354385866b0c3a0db41bd8aa30e121be41958251167e02642d085dc813301941d7864b01aa18b459f85fb0c9a17cc1a6862b0a2617542ee4065875e148459d80d916022cfc431885f01aa2d041a286350ef61e043c286d90cd61c3c0328cb50f4a281417d8f971f7e0e2c262836d097e132c0e781f105ba17ec34285f30cfa09e47ca80990551019631a87850e1e0364580886310be1a2459e899f05fa0e2c1c98ca100ca0c941298dd518f11a261d780d916022cfc06a9039140a0bec2f5c30719410ebe06c8b01167e03543018607167a1a245a085eb06f60eba344c603068917ae3448b3f01aa189c2f583548e7f1da4120916c8d1318b43278b3f0c0e2cf430180d91602035439f8289140a1da43b687510b760944344862b0a2a0d041d746898d12035239fcb3f0c0e2cf430180d9160203541aa868986220eba2dcc37d0c1a1932290cfdd167e181c59e860301aa481406c8b01075f2a8c4cf839785fa1cfc8bf434581b22c0410c82fd133d03660078397068a2d0459f80d901aa0dbc8d8864d0c0612ec306821905ea0e84727820b01c10d160078b3f01aa0dbc8d8923d123219341a28b3d24ae267c55182530bba31e21cbc57101b1076e2a5909881b339d406acacf01b22b442a3856301aa07bc2cc40d995ae2b3c83d80d911662b3a06ccacf0ae203645608371152a2b2c56b864b251a180c56a91b50eda41b44be40d581b22b0456b8acf03b6193c1ba80d515a213e426e8d6d075e0e5c65744f98a9611242fd91470a823eb427c8196875f13746b68c3683b715c4567411586e234e206cca3b022a2b3406c8ad903b61bac18e831f025e23f41d7823312f90ebe567854d0c5a2b5c4f783058bfa191a0edc75b15ae2b3c699857103ee0fb494686030b722b5208ac0d915b22b3c4a6863a81b3036456b8acf09f60454568921b20a218cc47e877b0e6613fc1df8ad3079647ec56589ef015e220208acacf0a8e0e1c6118ef081b32b3c566854909d6220c45140d5801e2b3c2a38563104e03265498a2a80d3003c153913f050a445a033c1db039101960e7821922ba0b7424d80f50d11018e19a925e80b30f5c4e9400f9a2e0c1400785210f8500761178fa2801f003c02c8860801f148476e88031132003c68b87c71db6007443d886b0a4a413c3d0401d9a2e1f1c43d85250e89003e76e800e803309b45d8400f803a345c06a806700ca018c00c800f00d203240a38ebf02ee2f9c43385db223a)) (q (ReplayFast.packedGroup 6 0x46d44aa4f918d2606627c3c28d01c13e0e1ab81b70c9d3dfe306860b01c13de64c08987130a06144bf4f7188be28ea48bc5a10bfa181c48b8f831f6a17527b4ccfd0e113d861b992429eb30e5461a4f5585f2280a1fec1f1098e14a42c642498a4a09220a5c3fd02953d0e17e90949e4f41a452d4f25972624fc0f88b289e1b18d43bd8af10e9e2b947068adc9de70be410c4e6f8c0e4a6c946864d050639ba48fc9151f9d034e2a880d30ebe1a12261c4c70986247a761cec30bed3b2e27a8ff088d7130c2354e8f850e0ada737c56d0709093e7d3824f0c99392621a85d89c0717cc2fa85a708a537860cd8dab83ca079c3274d4d9b561dc4701411d805604747d24b49857a012c6da4b43878a0f2449049a19a3a02341d78d4d0055246e1df84bd1fc5245e303928d13421932233c549114503562b1846701aa193a281c3cb0a0638323b6c9170eda246a228c1910a9a13dc228854296732ce45a18b48879f0f3c6f08f7908263dc26f0c419081e3e1215bc2b7058136ee2fd90d3052217c259acf91166936467b58d91082a3da240ac60b23f1112e22390d2880337842258814829710042d0814a9b330ed428e4d87a1521d726c2c5a30ba90ab604a82ac916b22d49184b45968a361420e84191b5136166cc841f1ef1360e01383e69353131c26189a8968b3dfc7c6841b1b552cd659a84c51689355e4d18fc696272c4c6ab444b889603826b0c05507c9355e7ac8ecb1b0d0a4617582909a3b17cc2fa808f075d1eb668e87ad1aae09c47814d1d9e323e1c7794cb39aae3c3c20a8f0c96e30f841c74b21964235842098d5e9643105c20f8f248dcb358c79384151e51000e07782cd05fe1b9433986c1000522d645a8d1c96373d846c4841b1ea92c4e5898d850826360a589c4171c912c2e172861290df21bc5b342939d1e475c149484f89d6213c1d68542944f45f42d18a92944339bc72d48dd877e34020e8c06b206207441198d211442237450cc8cd025e26da46ec06b1a4204a46f38a1883a301ac0e88d210252288450c88dd025e2c2a510c80d143328640e889f780d618d43bd86eb13ed28660e8806b0c6a3484094877b0dd6006c50c91951442289c0e8806b0c6a1dec3758d21025228648ca88cc944f46644db4a218c6a1dec375806b03a23484094801b143246544e0806b230a348250cca2711ba2884828915914312c2e6f38a1895b302340448dba8d13094c63241d180d6074434486351a421dec3758ad9161604bc81c4b0b927a18d43bd86eb125201aa56cc06b1a4224de09488649253406446646b582ca0caa344c1d10d6a18d43bd86eb00d60c7c3a78689233240e2344c689127a24a427e85ac8d6b1ad431a877b0dd64112488c6e1058d1ad60e886b50c6a1dec375806b063e04a43c2870f0f0219ac488893723322dc45b58ffd0ae20d7c3298603236a2d3a49bc689126e149449449118c6a1dec3a79159229a0efc2d68b868d6b0744488806b1a4204a40978b1b22b22c4a0e8c1d10c6a1dec3c286eb0e1e1ad456c806a90b714942c646b5901a1ad48298b808d6b3fec35a852510af18c41a58cb28d6b2dac3a58aea83a307442a9885b0d0907467fd8b131642149431987810cd6067c42b88590f061d240e88b0b055717fc0578f4283a313148da852b0556187492d82d103a21ad283bc08d01120b12836c54b11452c061df8b00a0a748548118d329f731b847dc82c6a08f0504919835b187539be1df87b686b70c5c142835b0d2639ba580c22f16013f5e0578f7c909f13ac7eb884ea08b379c898806a93ef26248ca89f6a0732ddc4db901984760c727c5c2c51f160b1a80acb4d098a2dba7a8c25314a91d9e3b389190d05383e88a856f046e275a580cb010a5d1a26344893c906f34cc1f58ebe81a71a14069883688bf15ec22f4dd18c06158c8cf4d17a3623d421bcc3791a2d2cfe1b78b3e80d3384403447a18ab21e8204bc0e5012d05462058150902f03d46e8400181da0002102c553040914d604185348d1f13b434742559c1e17ca02fc05f04a90ac604482b081b7036c40b48f789e223da802c54b203134fe2788d3e826709bc09942bd8bfa0af26e8c49721810ca68d88328940b46c4502468992461a2449444b39eea3d1c30a8f8081bb374422a80dd22ce12ca7ffc05307d1015e05580569fc31e1438787810cd60bec948876884d70dfc1be826a96630dfc598864e9fa319342bc89a29f970dbc61a420f841e48d27e4c96b0a4a259a7e3d10707413ef625684af0c9520de86c88371fb93e665bb8b9120a224f27cad07324c93d76540852514e53d4e2928ae89ea322648fb4f4f825e0f2c7484e4d9c9a0b027a5c8ef058d3cde3178f1b8a9e191a07dc0fb05853bc66e891589dcb17fc85548238c5e208a76ec0ff208d3b6e2a986849d87182c2294e859a3e3a12108c9ef04220e82026c04d00a207221b6c4dd17020db46734ebf8ae244022afd0f72046157a742c26505c20b02736c0cd01be138a67fcd1f19fd393682382c29c4b033c06e82129c170e0c2b6864e8b5716ac7034df78a8e191a6f9cd1f181e0b02259c84f096637426f0c4f10ae50a5614a85f49ba313ac2a48d3e9b43189429e4883a2f625a222cd27b00550f6e1ed845887030e040704511815a4052285d27b11050f5e2aa85110a1614241eb8c3a8a23) (ReplayFast.packedGroup 6 0x17404985df0f6e3a1c4dd45df936626c44a8854706090036094824323fa035c0e88971128e1edc7438b49122e00344bb4363918a1edc463436181ae07d40e880d7118247f47a7894b131e2d244bd41f582ea0efc1e5896722c625a20c3c35f249104ae2ae835f168d024e31a87850e1e1e0c3a487810cd61dec37586ab03ea07c48948ffd0cbe196c1b183610d52061c893809308c640d48da84a70b15017e06b86350f0a1c3c0e8805f0bbe04ac30781f107260bd40e9865522c63efc4ef46559f7e4312307c8e922c6239a095c65514e1017e527916314990036094823123fa035c0e886350ef61e043c286ab0eb21c3c3078723025644a47fe805f123a16ec03084a521d20032391c8f30f6e23d2307c9eb155a2d2430746cf8f0614a4391465186fa194234cc7810cd61a6436791631fc2277a367c9dd14de29dc6e887688d33293c6fd8a4c8a6f14a429b4655a2c629e2307caef0f6e2b9a300c5750c95177e25f85cba2c6290229bc3c722a914868fe88d4897f3c6c51f446990fe446c21a4401825e3482011c023080111562a4884e867f09c419f444b8b4e112a02cc4ed00b108460638210887f18bc2e543eb9d0a12fa06cc52101b10cfe24b8d64856303bc36741c181fa0ac206bc469022a11a40e0853706de1a6419f8303087e0fac303860f01ad0fae29b8455067f14dc34c836f038211a46f8833f0c0e183c4d1905307d50cfe23481c11be214dc34c836f06ea0cfc1f58f7f15e50cfe1b9833f0c2612d490a40d786de0dd44d1808b01124a2406b4455872a37da1f5c2071c8e028c322928903920464916433f8bfa391c6de89ec838311a434c84550382385484a8d3120be2a5c69d833e8383115434c84690c62182c303860d0bb6495c29b836f167e37dc1ca81c110ce28820e0c20706de0dd4021817100f6041484981c90382421c2ef86451ebe009c1f545378d32180c23487cf2129115634c84690c62153429b86011d8a188430f88b306e6192429e9023096a115430980290caa174c83585e08a6f11a42a686990c0618c430586070c1a386c1b78649167e2f5429b89610c6a1dec3c0866b1f4a40744c345378bb6402c1ca85369c37183484a830901fa081c75886b5073d38561b78af29bef18c4666c5db197128864b0909b130d1a6623481f70c9a0dbc7fd8f0c8a6f09a42ed8537201e386a29bc5db0d3111a629b8a211bee11a46668f2c9bef37dc8428a211bee14dc2348ccd207601aa234c469144137de5108ded0c0611a466686350f0219ac57b91b515bd33361f786f2944314dc5108ccd1c2a37dc796c98913063de42fe92809bef37dc1b789d50c6a428c6908e5b02520efc7964df792d625944b084c506de37da70ac9c512da232c82889b5130e2d244e54ccd8a6e288466690851c2a291c70a85371442333481dc5fd0c6a3c6c51f928114813c6e51e818514d20f2c72d4e158a6e288466690850a6e0dbc4ea806a9bef18d48ae87810f060bd43358749074246d40f78e14999b3c6c57c8df71e3633342fe928115e1333631a877b0dd6333278dc36f13aa37dc7cc8e319a4246145c34df7950229ac31a87810cd629148da836f2075288629b8a212406262490185fd1e3618c47868df70ac64a342ed4a219c6242149018a470c623f749018537144243626fbcf0d174637da827c527209d38c67ee8537240618c486c8af914430dd42fe86070c1615142ed9257134627bc43380f9058d2756091864e8a6f38c485b8537210a47f44aa894f1a42061431a909b025228844a845378a6e3e8c4b0823713a914de873896b12ca06144b3863512d2396c29b85492285439e860836f13c2276c31a87810cd640ec8da50c593c2276c0c289dca16f38c490190c5216e47f44a450c5a40625849018e3113aa430611b8fa2a16f4214718509ba3fa254a7c8c23713bd38c67188f912136271446590511a4226d409491591379426e7c886351bd21dec50f8d210dd604a48ac909a9f23278c4b68a6b15020be483c4e31a406261c9018fdd0c063bcc4fa4b4985120af47188b490026005c3db90b10c4e3e448a450b1987a433c229452b8c721e0c3a4852a9e3718bc78d50a3938e26b40c289b688c30a242fc8359249212d42304f1b8bfa3c6a84dca1713c6466446d469984d21a62805c2032016386c433804302e23ac284ac2030741402e13483a09f9f316463b826f17910bc617883a09e6b0cbc73b4e858116023c2a0425f84be3a12778c31106f60ca46858fcf1e690a5e02582969abf152423385711d7e455c7318f488cc313a41e844ff8e6613fa2c7c58f1abe354a19fc01b15e50cee805833f0676198428e40dd9de245648b183ad01b9019e2ab8013028a019a849c557221942461b88c34995f32bc82a506b89e215c483581f69ee32cf47b8508b91b2465446350798c6a1e04822c66b20853f7e7ef86eea07308cc6234f2d8f6e27026e2c12f1e59072e0e58dc4824313d40904e31857a013c6da425f9a3e097c5674297856e38c406682969a17342c1ab4fcf9a3e471a2b2c5651eab10dc0324255850e09524aecf5512b93f1e26784929b87023404480c701a2370a35ec4391169177e1f085df079e019213dc6bd04f50fae1f58e930be922d603288b521ce2d140324fa79f363cac28d4d5f8b1e357c1368d789eab0bf47aa4fa5929e))))) (q (q (q (ReplayFast.packedGroup 6 0x39cc060819d07c511ee1d185591fd2217c8f5845f01820f8a085c0d502060e8c104836f06ea00742ac810b0f62071423ac16502720cac806410b803a17ec32080d504120dbc2a2837506e615640528487090a11ec59f84830a42070a081c20906de15141ba837301aa00742ac8631072a11d43238fad196e155c06780a51fd2040c0858be10bc232b42478bb5033e29d408c877f2566403429c85188aaf0dcc184447584120dbc06a801d21f63fa41ba80a50f620464806810b020641a42fd83950ae2485427881f708ea146458585c308062c6c03245218c62117c59e80c10a3213cc28f81631c921af2241d215167a2c0c3698eca8413035400e83a10412029486d83088413035400e839f041213441d085590f62071424181390a42006c82f86b5201914ae327864d03ce0b9441c900d0a72123a290c5fb21320ebc311922f0c9e193482f883b091e11242f68fcd20190a7627f829c88c3118483045058a0a1a5c147802a89a304fc8ef420f88924822104c01d01aa083c2b38208841f37742fd85210ad615b426880cd014a13648039103123e014c223820f07cd134659f8f7f0c9908266ee82091c8629843a884d11aad14866ee8e4314c2134451d401d803a035a27fc0291cad113e7bf924887830f044be41458aae06442f481451c4e1eda225c21f0e110af68fe89f284d7091c06b41b38bf63dfc0d940d581260af40e880d504d6113c31a9031045e02b42258d21025e04a48fe8175077e3ccc50a444b8f0219ac295844a889f18d48fe90310ef61e04117874f0cd602b446c9137089509ae13580d5057a0744049907b1a4204bc0948175077e3ccc572426b857a0744049907b1205035615e809303a20354135907b0c6a1e143878fa3045e02b452789df14ee3efc1af81f121b229e2225c4490a9617ec7f18881092212f407f86170c0640cc50385f50aea3e1a135c0d5057a18d43c0866b0126074447188e901b223447cb891b02e9035615e81d10126238452086350f061d2406a8175077e290c51c90051fc607c451f84bd10b502b62fd82891b6a02b4053844b01122264502869304d63dfc22185f487830a3c50242bd81260af42ff90ab057a113c1e090311a4208ec50c43c189fe148404986350782240c572905115dd0f061e0852b877e396a290c09301aa42144c1444f857a01ac22784ff86de2752227c44f012512fe2d08607252e100c94a444f82ea0efc52083c18bfe11240ed88811b7a187c05385f7050627b21b1c75f0f8d0af615e809311ba05d215ec2bd06c647f48428fa3230611f4828895086c70af4049806b089e27744f0852522aa0d8c1df83c113bd113e15e806b06c6024c7d18175046e0efc4b483c186de46c44098e751fc622040ed857501fe188c8d280e086c7024c0ba83bf0c6a1e0c5208a3f0e92290c2248fe31102149439a8ab10c4a00546dd42bd81260af41b791b10f8d0af62a287c7012503662248c3d0bf2189406c41f5804e0662049c01d001b024c0068a6b057a24840fa8b5b20a22d346af8b54857b024c00680d7160e24840fa8b5b03a241445a681f115be2d241b18a1083eb00340498a6b12423484094812f1bce2d320e0c2531511024e00681f5012638c41e0409383ea0af41e08093169200340e08af08127024c006844f06c634840949159143d113e227800d03e23484094915916fd113e0068d210252456449643c1857a024c00680d71b9239843ec896c86c739847df42bd8b2207d615e81f5001a3e6403542bd83ea00342af8b8683eb0af40fa80d7001a024c1b18d21025e40548ae82f505f62ba40e98a1686c72a046e48f5d0a550af60fa800d1266249c29286370ef613fc4968b430eda13c42b88519098a339c2138cf283eb00340fa42978622061a0fac1f5019218d43bd86eb14f646645b441f5819224b20e0c5fd169213a42a4915922c634fc93d813b1d1e2462049c00d01ae024c5298d210252456458c409381ae00344868b110802294a02fc2971f15003602f81c1001a05d41df836280bf017c0e080931479070602f81c103ea01ac4918b4f20a22d720fac1c100be003406b81f506220dec45682bd089e292c5328a6913b614940f88d6883eb070402f88ff03ea299453484bf1d9d070602f81c100d6248c0fad0851a4204bc4d241c180be00341e0831103820af40fa844fa3fa34840978a0a83eb07d44b242bd8a4223920e0cdb5057a452445681d30382004c0f281992422433c2b0844f1b410f0647f8a3d1a4204bc56d4187915a400c0e9405f801a05d41df805f030e0d8e1bd831121ca3e0c8a6405f80be00348fe9085030e0dec18881750796254445689b680bf061c00680d702ea0f2c526806b11ce0d8c02f920514e10d8e17a82fb03a627720c3c187210a05d41e5809313010d862d08a92830f05d41df83cb0b9628fa049c1751942348202fc1f1098a41c2006c09300be003406b81d10c6a1dec3c286eb0e1e406451e81f51b6a074c07e82f520ea061c1c541f5a182276a049c05f001a035c8428a4a80bf00340ba83cb077e421406b81d10c620d2c31a8cb90bb6017c34c805d813239ba006c00d01ae230c0e886350ef61bac4b291fd2332253c4d28b4912fd00360fa83611f4608c412191fd01ae18c41a581d102ea34841df83cb078e0f040948363001a18d45d087790dea) (q (ReplayFast.packedGroup 6 0x192413c03508511f3e7da85188ecf116c1f0429d9b6e0a72290d04d21e5114632590cb0c990f4e6028646854f18b454741ff8bfa0b1c85080a907a5076e8ed838a835f0dd47824145828a25040ff8b7b054e2e640ed8a910a42388c74883bf0792229c5a58d11012206bc1a2c1ef2469076e5ca8145128207fc5bd82a703b62cac57e8a910a422e748cc8e7d0de20bd4358906101223a720ffcb8b15220a9c0ed8b2b028a250457e88b70a920d148ac916303fe04a45ca8e231bfe06046e78454868b0a9c57e80d917390a9e5188145054e2a4429081db165605144a08b8b063e1bac383845103de07c41a28b9488a3076c7df8b2a854f273c51881451282076c59582a7209607bc0f88b95068a2e2a153ca31152208cc0ed8b2b05ee05144a087070db21bac1568323126e2d920a2ca9115fa0a9c413801b171611440c8854d0f9e28c45cc82410ece0d7c0a28d17114e3bdc7138c4e904f2bf45ce8b8b0fd315340c88dce854f2e2c57e82a717391d9e0ed8b2b1462481c17d90b483b71d9c3f48afd03b627545ce47678fd22bf40ed882705020d640c88b8a841f17fc267820f0ecd209e3f48afd03b622dc413818906b20a2461a4827952a033c2278c348fd30dbc57e41db8fd2250451881db16ca025454889cf10230be48ca82331fbd076e408862f1716076c5ce481195222e643f4920710222d945ce907b1715204622d8521114e38aa3f4cb990fd228c454887cf240e229c6f790888fd32e7457e8b8b06de05123e7cb9d15fa070c5c54755866e147a2cec59d0c761d5432d8fc28f6f2dc4032478f9b0e2d1232dc1690a3d15ae6c8856b0cb51e1e2e282ef181d1d563ea8fc309e605a428d46fd9f7e278a372c53924a51b0652882fb13c117968e18634882717943608d490826352a360c415082e3bb22f2cee91a8e107c775456b883e105c7b3436996421b921b2c28d00350d8626889e6851b17949478361258240042ed824701ae0a3462c9098851b0d842f292c1048e035c800928f0bb642648b8828f06224a3c2b5828d24664b0482a8369064a330463b878705b20d9437e86c11dc61d547e78f27193d0d961b48cc1070e0c941b245e5a51e4b0480085e50bb6091c62c877f8efe49d22f2d17106d21e3c2f2864c8f1f0d84323477f8efe49cc8c089e686c3190c9608361259632ba1b0c36106d23c7a1b0c36920aa4b043c38643062248cc0cc8f9b0026009c1b0811e8f0f417c729477f939a49cc5174779a32a0bdc81f476d85f2094c81f91948db713fc85842a584760a9436d8fed232919461bd864c8ac716c42b145979966355420f84131aa5158e4ca82f9140107fe2a7856309d6458c1a28bc517aa165c52b8a85075a07fc070902d1efe19423afc061010e127481a4755859a09b477141318cfe1c6c0988c088adf383c2b78a53046628023a8c645058a0b1c16f8cfa8e6f285c86b8a728e6b01540278f8a8e471c8c8a289da8e4747f4384d085129d1bd600e81d08da70224047848e8d7b2e2c55b825313851ad6289878688c30dbc23089d48d5345243138c3c8d3342bc3514471819a032c1c2434f869e1b4a237c46f08e11a4e14182c48cbf0bf4469465b9b1a104c6c740df81be419232ac0131b05183e73b84528beb209c28645e985c619322efc4131af50fde13492570c9906963f481a5082a0fda2e5c3151fe116c617e82fb12ad06960d28ea1034a34d470f456b9a3e489c1aa40fb81f639322b0cfd50881157e316843a8aaf0c54746452b928604bc5be452196f604bc4a04505825e26e2268ca1b025e237a243c23b259d0436053810c889b01ac11d844c890b220c8bd8f90888f0f24223444d80d609044ad43f9889a0f541fc43e5a1720f9428644838406134223dc311115911d618883eb234a0dec61a444b8b4e22aa223c7550b61110e03287372215110667e82b687d70c441bd88ac87c715d4070433b82b637b41b8833a857317fc15c800c87a70a1c0ce439f811a0224161439989e600aa011c8f70046267a1b9c6230875019e05480668273156409c41fd83fa164400e81fd01aa07443af85590d09083e2ac80ab1c690826223802a83fb03547fd80d5003a15640e881fd08923afa0fec0d5041203541078ffb03f9083e00e8856841302bc00e81d10bf63e8c1178db5015e2b947be8aee83fb00740e8907b03fa47f47b741fd942a149450e41c38bf6156482e820e8273134409c8504833b15340c783ea8283111c1e985a723a503060a080c0820713ac081414183fa081c2fd8fe70366227a09cc18d0272070a060d1ab0a8a0302081c575088103062fd8559235642641cf83a31fce3eb417183750182067401281391b76110c53a40c18bf63f9c7f481b310bd007606a801d0ab203043178fc501aa080c06a80c10c5e00743d081410742417c08190ec82830354060862f003a1e848768375020715640a090930386121c6a1878e8183035400e8559020617fc7e28dbd0c46042c06082030ab217fc6de8fc50c46042c7f38faf015e45bc0e28119033a14ac1d0419da45a2044324914682170dbc90091a51cea35b432640c18ab217fc6de8fc5015e042c181839922de071408c80c1134614aa085ce21089614ba081c0d50406035400e85590216191c08183a304120dbc2a2837506e611ec0608b3f014a11d43d840c18af2) (ReplayFast.packedGroup 6 0x43c01291c103da000414c8e651dc235640a681cd01da1dc4171908f03423f6204dc025003e009c61d8119025213d40ae8315021e004c1df8325045e0cf40b88347068605bc8b0811d096e19542058acb0846387422d83e7238207b404d864900160a642ff814d05c6423c0708d4d01c605f41628e070b9617bc92c891f138634847e4417d98ee33e46bf92b4829b17fc1638d15014e21aa04dc45b045e219c0be82e301c2038c07e81a10072002c14c809b0ee219fc697869b02990f9e1178013004a0cd41328d1f019a0b841ae80b1057e002a19ec31502ba009c0098025003e30ec8b0833d08060f9a0cbd22d242a065a460d031148122de18e806a915703e421a48a7902a28ec22e860d08bd227e5b6912d15d90e661ff916107321472441cbfb0c8d220609890f290b708748664857a4be375416041b787c20f9c0278d6e816705940db851a816302c484b80b2883f107c0324827882e019240fc23b079638aa405c3e11ee91f3e2da8e54822f045c455811a8dff1bfc930475f9b3a1d7c6d147c38e222a8a26cc83d0741083610684d924c51d8e4cb88cd03e2271a2f4c2e50bd11d1e4a782fb13191cfe1e5878c8e633a5c7b181651c951c8e32291128dff009400f83d70ca91ba6374831e8df7131c71f8e3c8d8709040bd40dd89d61bec06e46c188be193a35dc52722a91ade8c689390c951a4e2fe869287f313b41fc444b8b42112a350c41d104d040e2a58102869f07941a7449189223f1a12ac5fd04a91a7e2188fb889e713cc6cc40d38b22034a001c27100050846065821083e7436490181f28693483c55d424da09e010a091ca81069219d4126806b1d06202c26982891cea0dbc230812303720d621a4c675150e0d2400e43f58c0e4a5c04c83f48ceb2a0452884d3049a25ac17e91e70b5e16b411783bf0cea010c7068a69015a01aa33acee522c646845a48a7c8693093403583eb09a509361268a510d8227844b591e71bb62a02126c24d150e3f0c1268349150d0936318806b1502093400041e1a3460e840f08610849b2a1c12684d28ce70efc1e591a1008517ae1bd8311203643f48ce44d5865e318a100c6b30401134e1848af689530f1c96344599bde4062184c30913090fd6141845087171cfc709918a86131fcc52140e581ca341c254425d9efe1f0a126c28d003907ce1ba81f2847f07bc3ec4235a4be404416041f3a1b21dcc8af901e834337646ef826f1a1105fe1888d0a82a71adc4af8947048225d209bc6470c460d52099c05908b103de0028c5481cf07cc07b858c818741a418440bd80420234008808f049a17f42fb40bb9dea1f3a05ac0a90585012e2a88e44808726cc53887f316dd00fe117879080770bec17c89628003002c0008fa310b5002e2b7800b05f60bf44a2800110b6215c0ba83cb0e46121461181fc80170c1c42d856f22ba39841c9838b06be436413e85851939000612383070ac617ac2ed85e10b6a000401d834b064a002c76f816f02d205cc7148e5f1aa20444018840b026e1a7433a8071017602f439883f5084e3bfa005c85b0002158c005403b8ac60c1c644400b9cd615ba000c5eb0bc2102c2ed85b51102158c42d8247060e00ec021817f0696012c6a88001085219bc3388717204e199405a8e5f0672059419b8eef1c523bec16c825d001600fc77e842d08463c043b18efe816b102c4418428800300d40188efd1c5210b421181651e023bfc0008e5e809715bc025823512ae08fc4b6404b881605fc0f785b5009605dc19c8337016a03b421481330ce219d47168f110cca1aec0e780c31e2e10b42138f130d863c52061c1ef048e1614859827d034236fc42f84d2816b07bc1238d131ab635d410b82d904ba1afc33280b51af6161413e885f0b3d02d6205842d084e35dc3618d788097030c07180f501ce03b40f98d7b1a0609f402584d50169030e205817f02ca16d40a986730dfe348c6c08d790b8a207c6ad869f0d42085c80b87210186097237fc5b5085204cc33782390dfe171440f8e888dff207c73346738b6a170c2e38d8102663c720a9c40b02fe05942da86731a4607340a984031af119ce0b2840b0b6a10a4099866f047219cc44f87470b8e1bfc733489f894a207c4298e7e8e8f10a433782390e8d19ce11c840b02ca108c33987478dfe3a02339c7170b6a25e20bfc5b5048e3be46b9803301da10a4099866f18ca1c5c2e285c71e8225e479d404383de091c192834b0c6a3be40bf8d730f021e142b7812900b600cc07684290cd61c3c6908673071625b44f1880f039e3bcc5558f96807717ac2f0840b0bb616d42b18247060e10c4219842b00760d2c192874680773be479c8f3d1e76010401d8c09074a37ac38c90ad00851d1e2f585e1086610c40f788810ac6091c183817102d61d1c72f8e091cfe396427e827d1d0e1cda3a3c3070bd61784215856302e210cc21885db0b6a227c3a386a10e42323c64c8c091925227e71b8e391c763f6c60445eb8ac617aa441c66f04721bfa440c563060e327242fc5510aa6003242dc307048e25743bf8c4690af05d41df90851a4231e44a843098612268c86d484f96164252353c0d11f96151222ecfd10c9510360a28c6508ba26bc1298aa8853f0d448df4183881a125c14f86a10e4242fa089c11303421a9c0c1449f875a127c7da483b883a))) (q (q (ReplayFast.packedGroup 6 0x1b042c881610a3a05ac79580650c8a0574351814d06d215ac16c915f02d2104c0e7859701c615e48dc86130b6a044c84781a5119a09bc261875f1b46367438d836a82271d8c2cb836904da09bc3d685df0b1d013e02781792299013e02f8591018e3b9426e81610c76253456a80db09d23db42bd9261033218bc7e1869902fa141c032915f003e192432284fb1cf61a7c2ee81770a3a0da42cb8d8502d200b40278413034a130c466826f1a32044c6a041778a2e17040bb834d209203ea0becee500be0e420bcc0c71f8605c402f8591018e3b9431d894d09ba019455f836d198e10745e041618c763f0c27486b70a3605948a640c782c23b947fd800d0c5e13a47ea824b02c23b947fd80c7001905860b087391719058657f815d07ae42945c6401789d2005c93d86610c8a38ca0afce7506de15c42bd85792362036c4f7845f04163b32013c0270dfe19820aec05f09d200540128029062e0f9482388230a9220da0adcd390581050e50281f506b103b60e88b8c8167415c163409b9f6a48a202fd0c309d218bc7fd809b21ca45348b18645027603b4059839f028619841ad829d00bd050e32283fb09fe0b1c0df88ab08d102ce0ad840307fe03b4059830316161a9c22e40b389d23eac8618ffb04b2026c8728645003e1dbc0ae815b08060fec8a6916301da050c09d862f03a2057c7e1829d01662b64099805e82bf0d2c206415b82b60576861809b1a363ef45f9415b89d2026c8a690830869050e8e68fb508ae10d40b1851e81bb00a406e40ed82ba026c8b190c309d203b406e83d081db026c8a684e907f6420c04d8d1b21860fec8a68ac107f2439409d84e91f56007c3178435037e2fcc830832f08f1026e2748fab1ff6430c00f83d5013603b40a1854f0a92141c06e815724ba056c0af85891c4a2f9c34a851d20c2108c31d8af501aa2bc20afc17702f210c4618415b81da026c2fe8ad882af055c795802b1232056a06ec5fd0b5203720aec08b011e056e354854481db050c04d83d509d23eac7fd90c30a92141c076815580420472076c0ed0416229a076c5fd027a0adc143802b02ae03b40bb4143813617f43178646827b17f4125822301bb0a1c0af409b9ff603747fd809b07aa13a47d5862f2362221c502889906523cac142907f1d9600aa06ec0dd15e5026e2748fab0c5e1e247fd90c3214a003404d84230c762e3204dcffb218642941ea84e91f5614740ab8f2b01360dbc099802102b904ce01588991e15026e27485190af214740f48fab1ff6430c00f862f1ed2151415b8645229649f40b0809b08e20914610409b93de0e8a00fc01f0136031e02a80512299026e274862f0f12007e00f87731ff6026c0069285018e0eac274815b026641fc7d58ef115fd031e04d8ffb02b6031c274862f229a14240a1864520ee0adc2798cfd187504ce04d9141250a12dc0ad80c709d242bc9308f6d07562a9c61d802b244a191421f804f00924704163871102ed026e0ad84e9218617fc68090b907be41dc06384e90a3a146c1d5922509d218bc4388a27027a026a02fc05f002a1102063c13309d2031c7544133818e0c541898311003e13a43178d01229a142414e864500bd031e18a831302aa031c044813282bb092c6e140c782aa0c4c18a80c70267057401540c7803e0c44189831502663db406880c7003e13a40ad907f1be24244186413389d215542ff81331b6e3e2a0aac3130622007c00b801109d249ec32287350cc10476322824b20ed007e00f8313062a055408e808f00560ecc942411d823a18bc0be8507060905f600f8315023a13a4317829d0bfa007c31385f7011a055418983150056474c3b9811d1ff60ef42028d1b0be205f4006806509ba2f4459a90eb0f1d05f62fe817d0bee02341eb417d811e08220aac143023b45640aa801f0622047408f862709d236bc2fe8fb50be2453402a8939001a18ec57a4155823a055402a914c82ab04740aa804f2299057e76185f282ab13a408e8daf003e047c006915902aa17f434982c7229a004427483dd00922d0428c851d02be0ccc41c8b12823f17f4876411d803e0c4c18a85fd023a41dc015811f02bb0eac942415589d2485c31e414d94123d2a08fc01f062617f408e90770be9047600f83130495007e08e88710b5217f4274862f02b645347fd844b003e0f74125907708f10476438813b0b4e16a42fe84e90c5e0a7483b8c3a8163266446781f11391007e0ae80ed09ea146c04d8557004e004c00f802522c20e6421080b10c8218bc3218e1d023a1044247811f1cf205da08fc6430c82155c0138411091e079c0ae801f014e038419580db1bc104760ae809b0aae047419583eb1bc10476058862f1c3a187c0ae802509ea41fc04d85570a360c5408e830f0c921a5a08ec61f0c8233fc1a040b182ba13d483f809b0aae146c0f385ab01621a441bd89d50bd61932058c15d09ea026c8b0842301da02c428d8e1d1b82057427a907f0aae16ac2fd801f002600941cc81e7062a055431f800104be4704388814c81db10948b040b18136155c27a815d0a3641fc08f875b20f9026e013801f004a30ec32a80250026092c0ae9161084618fc21284f503ba146c00f802500262b2c04d80271876046419e834302de3874076833504ca347c06682e106ba02c415f800081db116c205815d062a) (ReplayFast.packedGroup 6 0xfb42e1877d04a60cb433685be8137226c0aa885d00d21ea4040808501361fc443980ab0dbd026e45c889b010e020404d86af0e5220fc06c80c910ee44ac454409b9136055442e806901361ea2055c6b1013744a406488a880f3153c9318e871a0a23bc7d885990d6614d2034c069103601a403c87f100d222e4034883f0fd2226a03cc06902aa2174040808502ae056c377406982aa021c0ae806900f2037404d82a7111a1f94410880510da06c4876887d08ca218c80487c50eda1df204dc06900f2006c092809b06a202ac2f6864c8157021c04080ab068e37d2055c1770137020c043809b068e3b4204dc0830102026c1a38dca8137046c3168079062239dc06e806900360494147807f00560d5c0558fc3066e026a08dc11b00f206342ab411b80f2037408d83470106021c0408ed11bea0624371411b80d201e400d8125051e01fc31683111cee17bc08d813f0055026e3168e77013504968cd807980d218b403f8083010a01e48db8125024e193c3258703077605f4760816108e23cd43528e9b112e078c04180850bc611cc2de8ebd1d6a160c42682fb0fcd05861c1816082fb17b4127416180fe03841928083010a078c75b886101f203f419b83351a6d049e0b0864d024a01a403c812703c646dc316807f11663c143b9817d1d8e0cbc7e9417d9efe1354052845282c304940348079024e078c8db862d00fe07b40b0857123723acc7e980a507020cba0b0c07900d204943248127236e18b42b881b113f6380a093d1b70c5a020c040859b049e17bc2f6864d03da49ac43583b9014a371c6e985130baa16dc6e6412580f201a43168125049e17b4325864d1c0249aa092c177010202145ed407980d218b403c8125024e01a40418087010a3aec12782e902c206c414a4161810e020c0428ebb00d2049c7f2821f1d4a08b42cd8ead049e01e431686491f523b5c0de85bd1d3e3b241368ed50b021f22093c06900f218b40418087010a19340938ebb1da6166c12782911f52195c756821f037a16f47528e9f1d9209b41c487bc824f01a40bb8078824b06e40b040798c5a021c04080851bca14d412780790c9e19340928fa90cae2f4a03cc081010e02146f285351fca0794012819680d3037441882a700d20204043817d010a379414282890a6a0a7c1a98189050201fc31690a70c9a30d407080c70c7640248dd85c309ba049c03c87b682fb03740be8289237105f606e806903c6061c0be91b8830f0d3c8db862d0c1d05f66da92491cc61b6a06ec62d01b901a631680dd106205dc05180a9015e18b403f8083010e05e403491b9183d01a605180a910263b1403482b50aea0d641be80e082f34524144831906b20dfc12e4177837218b40b0c1b10c8d057603f8eda82b71b74439415582aa457c44d4157a32a1f5a0aad15f225a20fa06ec1b11d89019e31284ef09d613b406e90b100ce00aa0a6c1fd029a010c0118b330d7601920a6c02300ca053429283c922a9053601181fd029a2cbc29486370ef629943ff89a4829b14dc0118064826707fc14180a30aee0f8a090c2890bfa074c6da818720ee0bd407e80a9063219a412e835f241901362a681ff009a0672011c1fd01aa04cc02f80230246010c0ba83cb210a05345a94023824204cc02f8155030a1bd40fe80d51f4618d411787810cd641dc83c91b505ea180c16381d30582432405480a315ca0a0c0114155803a1bd40fe8121026603540aa86351f461e04117866b147a1d2c14481d305ea186430180df1c0505560fe80d5210a269c0a6c74b12fd04ce0fe80bb02661c244ed4133826602ec06a8175030a0efc8d089f30e962852099c1fd01aa02ec507867302e9048605d86f50bfa035459d81fd141a05d41df83cb2342285208fc4bf0bfa000208bc61723e6161a05dc0bb0532044e31880008177007404fc3430675013e4928b0d03e22d7a022c3ab2269009e1d781130265005e00b811f009d005e31784e9009e009c05d804508ce053400b801f09aa017c04f8117024105367ea85a904a9048626a831b02ae112c315409f802e18bc00f804f0176135402f84e907c9011601380170c5e007c02780bb09aa17f402f8607085e44442d090c90056046c1eb849f0241009e00f80bb009e18bc26a80270c0e10bc8648660804f007c02f804f017618bc26a802710e2005c2fe84e91a0245342b081170635009e2d485450cc1005e00a801107ae017c063804f003e02ec00a8013063618bc00b84e90c5601942338cb50b2213740138af5001a01541a58b1a804f005c27480470092011443f87510a1d005e317804f0bfa191c616928101ba05344538303004e027c00b40278c5e007c02780bb09aa013c31785fd0c8e0534616928101ba017c013802a829b00440aa40bb809e30b402785fd21da18bc274804f16923f5405d854924aa142c75f40bb8176013a089c3ad187902ee14485fd102a2754701837f0c923e9c05d86a8818f013c2fe801f22be0fd402f8e54809f164402f801f09d218bc063915f1dca05842bd857902fa191402784dd1ed218ec56c80650bba056c122864d2486170c52d908f071e1a64162404f818e05842bc863b129a3f0c772805f09d22b5406d804f0c9a044c8a6816520de1472089c01f0c5e13a4063863b129a017c7728ad501b605f4283804f0c9a24e473d8fc32362)) (q (ReplayFast.packedGroup 6 0x3e06e800f16fe2bc40118b55170e41e42bf903080472bc45c38c830159003e032810b01ba008c0ae800f07d62b147d18e611a4205d41178129077e019c572818520a22b74568890280cf04a441983d90126019c93c400f95e6008c007908502ea005c4d383cb1361003e8cd8281050a4674188837b236217fc0a18d2102ea0efc842812902b61554007868f0a21057626983eb1701042e085883315e21bcc00e415b93624144463410b8216057a0abcd6f0019042e1b791b11cea193408584bb06e6055c7b081e1152a079c15780d682af39d41b7864d097646c4427807f86de01fc4ea404b809603740aac9c30fe62e220a5c23b0e7d050e900818d041d049e093804b0001049e06e804b024e019209fd20506ca32ba093c1271446270c5c482f9054a09e480e86c9243a094409f86bd171a181c0a590fe827f0a9413c917115e9049e09384851f45049e4de8de9143d03760258a5d14fe25a406e8a4f05fa049c533813f024618d43bd87850db21c3c0a1800d11d208bc156903d148229f44ef835f13a9050e4038eda827f293c17e9078824f037453f8969024e23a409f81430c7214948618a6e828729fc8f48a6f0556000209fca7f12d2037452786350f0a1c3c11f80dd246a19d2093ca4f05fa404c33a86350f0a1c3c1a2839281bb29fc04f801d14f5012e06e81270096046e8af8a4e809729bc4b4838705fa29ec08d806b0096048c520813f14ce383470b8802827f02b4117817a809717f417e8a6f23ce38340258a66824f03740328127070e04fc4de8eb90f22254c1178143130627042dc908f1b69050e4c181d3138104fe8048fc3068e0fdc3168083099622445c28ab50eda094c5c38a1f15e20c1409f855308762dfc5aa84c504a60bf41cb8c6118e2180c515413f93aa24b41af812f0dd1049e8af89910fe62c62092d1d1239627f206ec01701ba277c50f915f12a637f425889fc81bb457c123830723a2037408dcdb123ce293a06ed1d1207226f43618990815723ec467876d11bd026e3fd8a44810f14144b7408594de26c4041cb690476020c7d18b6c81072da4265915f161d020614480ad0e46156a009c19b0332004c0a1407f86de1184144864f2492028c1ac81e71efd01e653688f1012a279a034c0691b6602ac03f807900d20e1c089407f802e021c04d80dd00fe21a441680d910fa01fe04d80dd0f0a1c3c37586ab010e01a40418081010a01fc117811b024a223c4028831225e0c8c14481fd0f4604a41bb80af1c4245bc7db8de2824b08bc04380d90fee1fd208dc0830d56021c040886d0ffa44bc41587e90f3d01fe043806900fe003443687e9105501fe03f888f010e01a403c8831052e07f203fc08700f20e1c22480d90fea01fc057852f0d061a4c86f40dd8db201e404080dd02361f8c70c87c08237037436c80790102021408d8e5d1c321eca08dc7e10fb6020c3f286ab010e020489787dd03861e5206ec6d900f20204042811a81371b6403c8081010a026c06e811b90e61faa06ec45b023608bc06e411b810e01a4006888f0fd220d206ec6eb063a203a04dc72700d2026c08d80dd0299046e393809b010e01a440091fd105a0fac3f140dd819221f2043c8af01ba21d4055877b0e4e021c04d8884810f037443a808701021c9c8b2812522d2046a092c4eb1129046e45780dd10ea01a403c838703a202ec45287ef030a046a06ec06900f20e1c0e8812501ba2292092c06900f20e1c0e888af00d647f43f781250f4e414408d412580d222bc03c8fa3045e398456b8d208237007c44240dd81924814418407980d201e431a409b810e02048a9407f8d56020c040811a80f301e4034809b003a037414c88a100fe22bc41a836f08c20a244ea8359037204da08dd12f0f350376034801d0fd601a400e877b0db2020404282a905f21f3204dc079013603743fa8069210a1ee206ec069051a01ac84287d2813720d414688ae80f31fe403c809a815718d4034407980f220941f5885880f31fe403c809b8fbe3904428407990a201a40e880d5104a1fa4423406980d205543de806902aa1fe404d87df01022042034c09b00d21f6c04d80690f5e02ac04d806900f203743f3407980d202ac04d811b0b221f8a034c0ab01020214092812703de07c43e4806902b61aba034c0ab0106020403487c1225e1eca034c0ab00d2020c04080c9229e01e2093c2fb0156464c04180810d5606aa092c125046608dc4074125824a02ac17b8081010a0a8c36f86b12252048c0648804824b0bec0408085189502ae04d8069010202143ca879701561e4c1198c4a815701a40aa879d01361e5417b87928137026c06380aa8237020c040812481bb44a40f886b10e1a1f62055c0dd0d5a3fb405580690f4620148cc887c81bb02ac034808301021e8c402912f10f902ae055806902aa03243cb87f9024644a40f886b10e1a1f4445940ab82aa020c04080ab023603744218125a25e04bc711411b8156046c0d8809b0c5a05540418087225207c435686b11fda1c3418e8393071a08bc17a835f0c9e191c16385330a6209fc74f411b819202ac041808102361bc4358912f008646140d6411b81920c7c8cc9185008502ae04d862d00d21e6c05581b10f32191c8ce8533204903760d892808157026c03488b30ae207dc31d835f213a180c69987930292) (ReplayFast.packedGroup 6 0x24c045819f002218c414c85fd0fd20a2404c808920c20b1468685db06961c5427f8f2f1bf23194169821b2176362402389fb0279022604480a3015205e40c6818904b9026e049801b011617f405280e70a9a3a140118011020a045405a860d013608bc16280a311ed026e0a6809a816b17f40c786530be6347431280b50ae6091208ac5fd031e15342f68283050e194c4d0838503ca077c78341058a9a00442a0818b1e11039e2b880a58046006c0a68af08037006c0088631014a034e1f58000814b029431a87810cd6034c0b0819715d1034e00d80a5004600442fd863109a63f5c00040a58046034c052822f09a6149408a80d30046029411784d3030a02ee8188a44814b034c011801b0022134c29280bb0bfa41dc08280a505ea41e407381159a522b7a082cadd030a2bc2073c5250c6a1e1438787830e921e043359079158628f44148adf0c32039c38f83931a4208c412181750786187424d82dd039e04b409040bb89a618d43c0866b01762b7c0829042817718d43bd874f017638344f8410593ea0bec56340d38046006c31a87810cd61dec375804315ca20bc51f8adb063a410c11782f502c202968508133179d017611786350ef61bac45b401b803602943da80d3170e2dac02e817481a7008c00d80a523360a14392919d031a0c4490083ef06f618d43c187490f0219ac3bd820f00ca034c06d81018a4e05ea06dce3f0182010a069c01b014a1ed45c340c1898e045a052caf9014a18d43c0866b032d029657c817515d60f2c570401b8046006c4fb4023901a008a049c011022501761e58b5680470044089802306c6017401183eb0192003411788c080470324579801100450176008808b00ba03540648a7b206208bc069800c811700440e8404d9352019200ec28b1a3900460d78093003a00440268b8680fb071473481c88023004403e804d0116156484c85fb1f5a3f9c95280c1114e03341038fe9014a120c3d8811902ca1d141b78e75026e04e476683c10a3a17b43038839028242a4475408b84d6004603e8203011601f400883a1214e27ba045c09306de0522008c08b00420044044811d0389024e08a807d809a01f4205800e80fb01340d0809300fa0dbc4ea80db1f9501f6026807d1bda055a03ec1a124d201f4082800d021a040427f8e931ac21592086c4af0e81041603e9269020a0e6c65c4105812617fc03e839f020a3f0425781091475041603e81a124d2019465c81730f1d01f60d0809324d2058c082810d0c26033c60b84b902be3b940ce8065079e01f400483b1220a06da0cecf591971057e0b181a1021a184c25c810524d20194006815f1f761d72086c1af0126182c086800d02be36dc4f7415f809a0e841b88157803a2bc2086c60b012617f40d7810502c63b940af89ef01c20e840869179014e0dc42f681570916441475783b082bf0084008811d0da504160b181a1095e184c082815f0ada0dd4327416385ca0bc2082c4af0342184c2a2809302be06942fe8f37034249a40708915020a0f8454584d51169057e04985fd0c62013442584e509ba137c07f8ee50de60b1c00e822f16721fec53d40938126480c0ce8149803a01345784093809a067400e8a7b033a00740d0926901260524818822f001a3484094847d20a2219439b4149803a06ac091409380ca18c459c84e902be00344e9886520c61c4c094814902ca058c04941ab944a18cc3bd86eb23dd06961b88e0b042203846f882b91b790686026819d003a06841b78af08343067400e804d0c9a181c5c3419da4d20d0c65c404d8ae244b40ce81a1034a032c27c819d034227640d2826b040e032c70885fd13de028c059804c834b27647088a3a8343394400e819d225a0324327837509f2003411781a115a6026a0d0d12d033a193c1ba84f9001a08bc0648e51003a17f4940809b81363d4c269419da25a394400e8af8816302c40a2834904a62a7c0f888fa833709ec69e4199a32a45cc82541979f462c040ba4187949a263c3f98b1082fb3d44519417b8a52010a06ec70101b905860b08ae882ef091c0064161857a28fa0afc62f1faa478c7fb850c82bb0574576874b16d9057644f815d00862c5449581f116fa057c44f815d162a0e34385866b00860bec5b6907b20862d420afc35f11662db20aec0c916d9004e73a8ff306de44b400d80db0af6066487a801282b744b483641438b8a1932034c0690f95049e0348aa0824301a432c40c580d20312085c0691c090376034868a81273d6c6c484170e6102166b38856810703740428083001e048437d80930216132c4dd410b81ba020c0858387001e102c3b9863b0bba132c02e89c08243020c17e82f501ba042c0078387081604843b989c10c7601742ee4121801e048429189ba82430f24205844708862e0411781d30611024e04180930106003c1e4811ba3ce16b2085c10b070e049400783c923ce12142d9410b94de0e2c50a40838106264406e89b1001e0a4c0f989ba8107037408d800f010608ec1e4845881bb005c8af8307090a457c092905881270bf44b44067812a3a8a025cb69080224b2011d20503a1003e093804b02160374032800f004642144c18fa3045e019c00680d50bfe3e748ce902509b6036c60d40679a4204a47d1822f10be46b4342402396322bc45c390311cc208bc05681210019)))) (q (q (q (ReplayFast.packedGroup 6 0x11b45f68fff034e0f4a04bcbc90026327c07780970189000e06b8002812f105c678400381ce102c06180130c8619040018427256e2f2464f803501ea0f4c9438c77154a19bc33886770cfa1b9c0098c9f250e31dc166827101de025c1c390e305fd025e11c8013193e059460a928718ee05bc61f8765064a09c40778007198207343179037213e043c6128d0f036a45d40cf8bed012e321207ac0e70006109c39e400381ce03d4001843881533454123400381ce18b431085db23ea18b406185db0b6a091c14c8dc11b6e004c321861f0c5e190405492872232343c0b2816f0baa302c059821f1c42303460384af000603fc2718599071220f460840a98c5a030c2ed85b5048e0a64073840b002619040808bfd17e22fe401a80a9069605a41c383a1000608d45fb40a980262fe4192833901522fda080c62d0186176c2da80e70816188483f8031048e004c0b48105064a0ce40808c6901523232082c299002618b4320834b070e0e8411a800518e6000c64d41018062004c1928339020231cc0548c9a82030ce419281690062091c14c801309fa04046158c5f0d4219bc33890270cfa34f43f68c7d05662f72080c1690c5e0c941a18339066e02a40c38c67071230a207ac0e70816030c3168bbb17722f241d285db178616d40758ba902ca1cb2075cdc1048e004c3178641000a0fcc5d3871d2232343c34e80b3213e06d45d540e7826a01945e480a719e1038e31783ad08da0fa2061c0c301ae329a06dc62f0842419a06bc055002618bc320824709fe092c1f484810165030e009862d190e2ed401a8cb70bc2176c213840b0b6a32a40618c65154a034e33787171a9d030e0098c8701de1e1c65d80bb894a214a054c271059a28d455240a7883a333a03ec03500663132034cc13187233946398cbf19ae300c19380f505b2125c034405b82da1d82017c49101ad004e01792a5014a004c18083031ee1004e017862d048e026c3bf8c49072a0e6c123862d0efe309c82f802f254a029432190d90c9a22cc061860701fa004c5eb807d1bc224240d18c18805f00bc05480bb01be190456c905b0c5a029430f862105c6296c86f908f0ede17440538649211900be05480bb01be190456c829920b618b41a580a5194a193c32688b30f86490c41c8607185e296c8478cad039e1cac3b78be100b63194053802f05b2100c0758cab133a10d205dc62d069618bc1238c49016b00343bf40a98c4602a417182e1238102a68248325014a437c186908f19f6038c05a80a900ca04d461f8ceb001232dc2e68335067233e46608c1509360b7408540a98c4202a205ac621014e02a62019282814f18b400082990c5e01942f08ceb17da2f2420d8151199e3f3c3b381ca814b18b42ed8ba28147041c109409b8c5e0032045c0170019020607482a105fd012e02580c916d1012e0068b790c5a29cc8af8187009601947e19009068e26d45ba8aaf0eda2ddc50b8ae90bfa0a24323808906be193c2fc89d506b214c4547808109fe1b92044d03d0e0a3fe2025c00d16f2457c0c38a73081618ec7e18347136a17745bb86070c9a0d7c49a8a17004717f41fa401b8046006c035800d009614ac4e8881f16ce056c5c6404ba2be006a011c01b001a457c5be401b8036061c03584cb136d006e035800d00362e5c596894303e206a47a78b8d0ae20604437401b8c5a01ac00d86ef0ea616b41e580830b5e08ec22683b71359006e035801b025e24a200dc31f00d50036006808b0096006c1bd83112382194417784d68037006c00686350ef61bac051400d8036008c0088089001a010c0c389b52026249a006c01101120034318801b0096026c1a5840111f224ec48688cb04a61de4344890511b609a413382271159026e044800d0036008c04d84d320a22412044c01b0046035404d84d30112006c06a809b0c6a1dec375800d2032260204dc0110c62034a044c00d20a2006c06a86350ef61d3c0068631002200041f58dfd117d003601181230022006c006896d14e637241248a52801b18c40088001003603541f5800d20f6290202ecdc90dfa294a006c00d045e026a025c01b00ba019402586350f061d24044806b127a00440118101049a41447d081868113012c045805d00ca029431a877b00ba38fc032404b804601740328101009618d43bd873301124424052c0110046061c02186350f061d243c0866b0ef6040400d84c701b616341bd81f11201022631a87830e92008c02e80650202006c00880a50112048c6e48f9e814b004401181010036010c0c38fa1124d0226011804b003601740328101227a04bc04488db07d62412044c01b0022243401189330c6a1e0433591a88097022400d80d50046017403281010ff608bc00686f900950226008801b01aa008c02e80650202048c6e48a7314a6224c09584e680bb0044318805d023e006c044800d048e006c044800d045e01741f5809b9f4602ea02ec01b0112017400640898036004404486350ef61bac051809b0225028e5238907063d026e00d80890116028c04d80890ca2022a051c37b06220d541428281233a0fbc20580a31e9214e400740a38bfe12d459884cf0c22029c7f58445032a0f6c015409ba04a0dec1888355050246741f785ff06f21acc2678611014e123c693864316e605fa044c40b0df2003a00dc01b0136) (ReplayFast.packedGroup 6 0x1904128800b0bb6347c5e48c9f19d600bc01a8c59058209cc3bf89590c2a179201ac0130c820874054402f8532091c0098c9f18b20a6c642400b805e000c01a80390012002c017800300a60102004c0030c5a102c2f0800880a7091c2da80530b8a33ac66d8c5904e6488a029c62d00020e1c12385b500a6185462e8273006602fc66e405399da334c62982d104e600cc068866f0cee1c5c37392650102337c23b8be8808300e40058247005e16d400180530b8a01040318cd280a700247aa4041808216d430f862d0b9e1784205861519ba334462e8c0920e6034201cc02f0006171c2e68ceb0c2a33e2005c02f0006002c01acbc90b8a2f2c30a8bbe801700bc001800b19a6336c2e2861519b9002e01785b50006004c32080350b8a33ac0048065086e002c1638c5908ee00cc068803919c100d614c802f0b6a000c30f862d0b9e1784205805300c601c4668803518121c64390867d0cf243cc0688bef10b63172038c615005d018e009815919da02ec66240538026190400582c708ee014c6298cdf00663e5406840538c2a3174671803301a200e68398686805f16d400180130c82327c64b8bb30b8e17140788c911946105401c805317ba01c4160925f190e018c19c8c8b181a0b740ea81270cc600bc64640718026000c64f85c71922325c01c8c4500c318b431780b480a7004c64f8c9700723114316862f0c82024416380b48073004c316800b10b6091c6468bdd05322202017c4771929002e02a90808007188400184ab014d000e04780030c5a002c6788c55084e039c2ed400b812e023c20580390006004c02980c5011a10b4020800b00e200bc030866f00e631145528c4080e7102c00980d118be09bc03a406180261c5c813807300fa0182039c013188a310462182710d1901c620580710cde1c5c81380730816004c06980619922317c64683a504de0182069c40b00fb09cc674807d1a9e31a2005c003011e00e404b8053018a023421680410816002c112902b005e01c433787171952353c6534071802610a461580d1184d00be084887a80170bb4216840b00261904160800b0cde01c420584290026190c316864101a230ac0ef88610efe00bc00040d184e6492a005c0130c820b04216840b0e2e01cc0058c7f1a9e3202039c40b18a2353c626400b8e2e102c009800b1922353c646400b881618b413980ef05960a6c03986770dce0bfc1c3800a811b102c0098c9f18b209cc0778033011903160298097011e102c01c80030026109c2108c9f18b2010413980ef011b01cc33786710472409c33e8ce918ee03441768c590026327c3208225011a042407f8c3f058e2fb418786c503463092046c08d21ba126460a909f1849014e0478053084e2e8a061cc590026327c3168641058e2fb4000877f04d6116c5cf4053812e023c20580030026190c32080c3193e316421c8cdb04e603bc0198005183a0f4c670805301c5030e2da86b8814f12b428c40978c5a2f242ed808f0c421cec83f81651769023e001862d0bc22f2462c8cf1014e03ca03ec013192233a4635403980fa16d400180db0072102c0478baf18b231442168041189a034c038c013188a03bc038408f80fa004c0478bb31792025c13681431761025e0478039179210b45dc807d01b62eec0098bb3081616d40a18bb114c633a2047c0390816036c03e85b5002618b401980971922336c65e827301de0b3c039866f0cee409c3738ce918d6171466e82b1011e320466c808d05ce21141d08c330f16002a04bc03300fa036c01c80e7081616d4009861f018610b464f8cc10ba6438413980ef059e025c1778073018a04243378cf70e2e19ec9328ce0818700cc03e80db0072039c20585b5002610e40618c8d04e603bc039866f0e2e409c6748c690b8a25e466840c583b20312061c033081616d400983a501d203d41378c8718be171465184a507e21c8433c8429185605bc06140f58066102c2da801300ea19bc38b902707e201842528c5f0b8a328a03ac40b00e903a61d28033081616d413980ef00e619bc38b83f281cf102c2da801319e22f0c64d8cd7085a00cc13980ef199201cc1d2866f0e2e409c1f884a519ea17146398061842e3a6201cc0db000618b403280e7159a0194009862f01e62ecc5db8bbb059e01842078bb907c211b4240845b177a2e9424e803901d20a8433381cf03b22eb47e08bc681e70194009862f083a105c6618c9107c21204139845b17ca0a840e540e7975e314420b8c5481b701f406d862d0b29036e5e48cf10806029e321864100ca029c06d805301af00141e940d185623212062c41709460312061c00517f101f603e864e811f076425380c480fb187c320807d011a023c06885f7186901f625680030026030c02086b9199e2f2464f8c5901de09cc03e81091f8221142c984e30816116c03986710cfa19945cf8bed08e633841d383cd0026190c3208cf109fa0f4c0dd8be702de0e7203ec0130d72327c5e4800318b209cc66080c3199e18b461f83a100fa19dc37380f30532000203ec6a119e1010603e8bb900822eba061c62d1f66030c21685d88187000c0098bc9193e31646608cdb01de09cc01980971f8221142c9840b1cda01cc22d84810ce22fb433e8b9e812f2f240198013193e09cc16786430c5e190461f81cf012e12746708477075a)) (q (ReplayFast.packedGroup 6 0x3d0c4c1401d89a60016002801d01062dfa00ec013000a020c58c8005001e102c041802d0f9e29ec0f884c7003a3d0c4df401d970e26f404c8199143d00160028013003a03b2002c02d003a004c0178b1d000a2a6a017c00f00662acc0178ab68067003c0098033000a2e245c181f1098e41c417a82fb144600fc0e9403394fe048c017c63503e2131c367402d803a004c47a802d000a24c2016c0831259007600e802d0ee62e0a016c01d005a00bc01981f10006003c263837b0622004c326864f0aba162c3a6870f072604948ce835502fe11d42e4820080671bac1bd88e9125e11ec845402f801e131c1bd87430ed600bc01981f111b2193417d861a8067003c26384c10b1500be3a1800f098e0dec8ce83eb02fe3cac01788c703e2162c2ae8f491506147a017c76b098e44e2016c0130ee62c7200ec00d003e0dec00786350f061d24009801d13fa28741fe88d8803b003c31a87830e921e04335801d162e14a4060401d801e18d43c2870f0f0219ac1928f970ed23efc8d391a90936132416e81cf06ce222c06e4013801e00448af8b8914fe004c75c8a22803329fc120893116b20f1c04a846a802700448af8b89002629fc7728b590952270a009c01122be2e244988a7f16da04bc19089c280170f5c2d48025002a15442fd8569041a06cc7bf801d01c1001619280d5001a00142aa86350f0a1c3c00b859100ba461c6904005801a005c0bb4003802600bc0018621006e000c002800a802700bc0018643002610cc0b581670b3e0062009c00302d632da002c171000a190c32080d6800b18b4566800519ea004c64d800319e210cc30a8ce4800b000c005862102d6146c001800b0c8200141238047049605c400980b302d603e46db817321aa00bc311883d068200b2002c033000a026c01987ab025200bc0058003002618b43208c5519e210cc215843119ca335c664877f058e0b0407c817302d60bac61c8c13039a04440c18cef107a01a42e28df2806700bc00580030c4200cc21590288067002c00186430c8205c41e9402f8006004c3208033122200ba019ceaf000500be00186e10006002c0b8816b005e026c32181c9006600d403080f6806b004c5fa8bf905422f32019c065000618b43178621145e286c1b083c917fa0124833851c805f002c0b98002805b000c03d800b02d6004c3168f3f254a136200cc0030862329c658842b086632b4321862f0c82188402d8c2f0b0a010c27e90831105002e01e8003196e10ac001862111121472004c41900c9000e0058003002618b405285b5005a00640048bb318fa317c0ac868d204e19bc03b840b0bc2327a004c62d003200b405285b50016000c00986410012091c68a8215005e05640198c6f166e409c33780770816178467540338026056401a80650c82004c1238d15042a005416184ff1b8216d403b866f204e2cdc01940358c5a102c2f08150805f00b432080130012091c68a8215058618b400c80a50b6a002c0018bbf1762185459b8bc917961b1c2f085c30e42102c01c4019805a02942da800b0006004c31686410032091c161802f006a2efc5da8bc90bc201040288403177501461df83ed0869010620584ff0c5e2ee495a84770f762eec5e18bbd08b60ea493280eb0e362ea43978169102e2eb201ac6410026091c68a8015058613fc6e0862d02b209c46378c770bc200ce2058c770b6a00cc63492b10cde1c5c604840318d500ce3178ea708ee1eec6358c6d015e1a1c0a3872100662fda017c02d0c82004c0058019048e345400a82c309fe370405285b5000618b43178c971766056464f85e1081600bc64681eb08ee1eec64a80af0d0e051c3908bf9006719e490f402f8b6a004c2018c91092e214a016c003002600bc123821f05660a641258055005a325c5d98bdd006a3232016c02d005e087c1258055048e0a64159800b000600cc1388c6f17b231a401ac46308361dc2019c003005e0acc10f824b00aa091c14c80a50c5a0102016c02f0566000c10f824b00aa0144016824705320294005862d006600d4020cbbf174a2ee430a90f317922f2c09885c3177500d63208643092618b4317803517d233145ff899b081603940068086806b16d430a8035199e31a4668833f0b86330a01ac5b513fe19bc33887170cfa30248798bed17de170c5f240338026325c5d98bdd191a14844ff402f8026002464f8013001231140058c5f042e2ecc019800302b2325c3168019014a16d42f0840b21de19bc81382572576170c05f8c90801318b40058019014a16d400180130c8200d40048bbf176218546748bc917961b1c2f0802f0b861c8420582c700732eec9328c0911910026052862d0016006401a85b50006004c3208159001231bc30a8c7718f6178401785c308160b1c63590ef0cde1c5c3438c0918da11dc6344009814a18b40058019006a00cc2da800319d21afc813867d0cde2a9420580090bc233ac06189ff0dee333a01ac5b50016000c5d78c4118a60cfc30a8c5118b2170c62e4019806a00645d78271188100661398018806b004c5d98c4504de317a017c0a50b6a18b42f0840b005e002c0018013006a2ecc6228c5f02b243bc3bf866f0432409c75540358b6a18540308baf1882317419f85c318a100be005800300262efc6378c9718a605641388a5f19d1002e00180130c5a) (ReplayFast.packedGroup 6 0x16bc2bf861c801b01542fe800d00c60fac04c8289010a176c00e834b18ca02c4773877701f500762fe8dbd00fd003600680a9011a004c05380a301060c82000c0630001000e00580c1091100060008003003a01d402a8017003e02cc81780a50136035473e401f803a01d400f8027005e020494680ab01c5009e02a801701ca04bc7118053005e00140338081030203048978095009d007e00e8075003e002c047401f80aa005c00f80b301b6029418f81f10dd61c1c1c6835f005e193a00fc02f0c9e0d7c8c5800c803b01d4057802f004d005e00b8073008e007c006801d00be379c068804480bf011c039801f001a007409480d10b220242023c01f00e6007427483bf1a36274c06b401f803e011c680846d08fe015400e85551a8a0f5c039914b01022b042fb822b10e1011e00f801d0b22137200fc01f00e6005c2aa914b0252007468086ff077e13a493d800d010217ec36983d7008e0c5c05080a8808b048c8f080a4803f007c039801d0bc1007e00e80a3229643947c680451f0a209c8758da8803b13a400f809f00be01cc00084031ec2007487f8080813f01cc02f85db00e603741238c5a80e7027c03940b5883e354204fc4e91f860594017851a803f1dcc04f801e814338bc0494091814a38bc091408f8176003405380a301a6140c0c3408b805e021e325864f0c060d7c0ed4083811e04bc04840798a26016a030c0a70009009e02a80268057014c03340278246021c030802703e202a403c83870116031c005806b018a03042fd80b9017a019c17d8625016a434c2f882eb051e3dfc2f3802b0142123a03cc087024607c4013808b017e4494358870d010501860918387004e022c0c0806b05f6031405f8079098a018464c87bf17bd031600580c10189009e01380a8800b014c017800480cb106c032406d80da0192068c4c700c903262918064800b14fc00240c58a820012061c543000903062248004817b064c00240b9832a001205bc191000902d627b8004814f153400240a38a920012029c4f10009006600c8052804f01ac00280c901b2009a041d04b010501ee83d800480c340840438079015e07c405b80a30616375a013c5fd0512009c0e98db520ee03f4030844f1efe0df430080e080c30dfc03d4027845e00342d7874f0ed6018405e87a500fe1fa43018027236a186406282fd014d018604c83eb0512189c7e6834b1999009e04080b5017e009c2a480c30a8e02e406880610182275403f835f1b2602ea030c0b5004e152406180bf025e151c896804f817e02ec0279190804f02fc89680b50192013c03084eb016a02ec064804f01a245648b1927b025204ec7f78e7103020bec22a80270181018603080c281cf001483d8080805f15c4002400d801a00ba058c00d01610396006815c80f3003403c40ab801a02aa027c00d009d038e006814481bb00343bf40db801a134206bc00d16690356006895c81a7003448940d1801a21e2063c00d103903160068b22818700345a840c1801a284a05fc00d14d902ee0068b0c817300345af40b5801a2492059c00d11bd02be0068a588153003452440a7801a2722052c00d1451026e0068a02812f00345714093801a27e2048c00d15d9023e0068908811b00344c5408b801a279a043c00d11e1020e006896e8103003401789d10fe601aa03ec2fd13d101ee0c9835880ef17f42d08283245e1824179401f803e0002006c00d002e024a039d159000901c677b822080cf14f40024059878a0192017c0591ff601dc02a8f25127e01645c9802f16c6131403384dd002e28bc61b80951eae2faa033c059127e00bc5b1801709d228bc7d58095017200145f1854924fa0caa02cc055172601dc5468b2916f20164038893f025e388c74e8afb01222e6c83082f51cf9016602c8071127d0166546812f005e2d8c02a8b9300ee2ca45178e2300cd00be45887c711620014039854b00f6430c275810322c6016493d86ff114634cc017840880f72de403b80731e4a24fc2a58a8d00c30184696407795f601d6896800480e71d2c57d407180c62bea034ced90009018e3a5800480c306040d4405d89420c9c16a405b871e10d4032405581920012001c003027d014e00186b480a3000c237404980060c12023c00308f1010600185c0807f000c84c403d80061e8201cc003151d00de0018fc4806b000c2d24033800610ea017c003108100760018e7a8033000c1da40138006191a008c0030c55002e2a58005800a457c0054005800a004458c4005800a29ec008c0830015001600580830009003e3ff82fd1c7900160028ffb001e102c1c3800b000a00445bf89bd16d2131c17e85230026157c5aa84dd07c20f147ba4013937a0c1c50f82472071004640680048017002c00880008017022c00540118022002e0aa8a7e800b001400e8033002624c444e800b16da465c00783c50d0a15445ac400b802600745c48003000a153c017801d00262274007800b00320c14511402f803a2e34009c0050066004c007840b21b2159c7ee835f0b3a180c25e8d9f23da185c17e802f0ed637144634033802600144b482fd21b23f741af86031b3d004e0078013081621244858a4f000a16443e38187160a465a016c3c900c9007600680170026044a002c00500262b14002801d1206003c263802c805f26c40638952805b))) (q (q (ReplayFast.packedGroup 6 0x11f40978e7d0a020bec1144027804e49fa00dc01700ea00f44c0400d802e007c0018055002a003400d90bd0095006e00a801b0062090417d89ab098a022a018c017010a08a44a78035098a10b40184035813e327466580f1079616c2018c017013e021464c82fb0452339a00dc05509ba013402b400d84fa0052001c003002e01d404089b6800700541178003001a00c402388cd006626b2006c015045e000c00d83cb1d2204a40188047119a029c2d680130eae1c3c00640319312020445f401b8006232c0318986800701540cf800308b63d3c4e28987098a00c2001c01b000600be30181008037261c4d580ad1395000e00b8055232e0efc0cf91990dde006c33580470c2e25fc25e8002803f005400f822f0156011c04b401f81ba005600a80b10f22034a00ac01500aa048c3c889c4802b005401b801f098a25943c889aa803f007c00a802f006222f43c888ca8063005c02a81f120e20bd4018801b139500c62fe8289008e418407d8edd186d00be4b08791130d007e00a801f00570204035401f8f22029c02489ca802b005c02a8085013e00444a289550452013c45d80a718ae252405b807080230bec82c400d80d2431c0068073016e18a40e3823d0185002e05b80a7038900266d5808d005e02dc0714007805e002c028802a800b005c02f8005018a021405281730b6a0f8401a805b0b8e002400a801f000e00c404f8fb701e6037c38882df05320b2403b90230022362c6b5819b064e05a46924011883e3dec7988f7304360b5c2508010806335dc20f8f44803f3c8420f8d5c800f017c0048085014a05cc062800507c200d40038d950c2a366a003c05f059a00540048085014a05cc062800507c2016c2da80ef083e09c4043803100de053c33781690d3a409c74581d704b6001c7bb8f6500f20274020401580be002404280a502e6031400283e100b6171c01a8d971e46005402982711e8d005602f8085014a05cc00283e1006a00247c080c500b6171c79182db1eea126c2da82f5013e3edc32e829904360b5c008c6050dad002602f8085014a05cc062800507c2016c2e380350196002400880651afa358c6d6809f1f6e03cc06f871105be0a6403b8d712046086c6d2843d0daa0b5a008c05f0012021405280050196266c0b980c507c2016c2e38035010e3d346d38f291f1e027c7db80f301be1c440368077099a3dac81181691f12017405f400980be02140528005019603140b98009107635ec2f48fb6800b001402f801701b2015401b805f010a036c06280a502e6004401c803f014a005413e80dd01a208a40438f4d025e008200ac0a5002a020c00f802d088500fe45d847d01ee005201cc01d11ad004602f808501ce036c06280a502e607bc72780bb0022098c01c80c700ea06640334039814a00e401f80d100af0324673403f82463ae44e24039848e0be43d68015019209f200ac247013e00540474005818a00141028038800b001404280c5040a029406884d2800b03141028039000a021400b80a5011a00fc32a852d03f60c6c020851301c500fe02f80c5010a02940b980fc802b02d4781400580be02140528173018a016c0b480330ab2005c0b7820503f6005402b8039000a39e4245803f0a7625cc28d40058ab20012065c99b05fa0162062c085014a3f0406285c30c95031602f8085014a3f0432d405387c2266c2594035814a170c086805a8053131406240258bd20382010c2fb05fa251200cc0df161500563688246802302142ee80850042009400a85a3006a0984008805f003217543248754802300d413080150052008447e80250b460d0400885150c9d00d60298021002a032c0148035113200bc0714019819e03340148021002a04143ea80ed0c96226400c41078bba0212082c5c30c96193420383310031040e0fc8f0f04e609bc7a68f290a5a4102080c02f0c95021e600805f02ca021a07fc0a7002503f65e08ce7104e335205fcd2b10763a5202cc0c7005a016405f40f982e2017a00fc01f132501f600f807c81ef007c32f40f5803e05f2079c01f1b7103c600f87468047007c011403b803e00ea076c01f08a1037e00f80de81d7007c86840e9803e383a073c01f17cd039600f8dc881c7007c78440e1803e33ea06ec01f0add0006804800081b7007c3bb40d9868e000206bc01f164d035600f890e81a7007c4ca40c7803e061a062c01f1495030600f8b08817f007c58340bd803e243205dc01f042502e600f8b1e8167007c52a40b1803e258a057c01f14a502ae00f89968153007c59240a58bae0002051c01f1465028600f8a9c813f007c183409b803e275a04cc01f1401025e00f897a812b007c5634093803e2b22048c1c1146d023e00f8307048e3c02046c7730001021e01780530a35021631d80008107007c2b14081814e012203fc01d124d01d600e88c480e702dc1ac4067803a239a001c5fb0005017e7e18000809f07c418e86ed0de20d7c3a48ff50c9d011e00f82890bfa16e4567401d8096007402a8042803b007c0c381f10afa006c0238f43130200bc327808706be4754945838d003a1c2a023c4c500f626943f98a64808b005c0254037801600da013c241130d007e8af8000801b02dc1ab400181ce0034000800d012e02a4049808d05f208cc02a831d09a64114377400d801a020200ec7530cd6) (ReplayFast.packedGroup 5 0x21400380c7003a00b40528011003603540978320803b006c96380068033005c00380c7003200b400d92c70029006600b8085018e004400d80a5002a052c0604007802e031c00880a900aa02e404280a50192034400384dd00b2202a003c01700aa02e400880a9010a029406880c70036006405e812f000e021a00cc03d012900460108019002200742fe80d6803b03fc00b801d002a094c00d8019018e004401080bd025e1ba41af80d713aa025200ec021003202340504019811a007400a80110042006447c808906be24f44ea8904803300840468015002216d41fb801901022af200cc08104a616d417e808918c20d7c00c864c803b023400b819f003a006c09780150022008402a802504a6466437486ef06be1d6432686030b75009600b819f003a04bc55c84950e0e2a643758323157a08bc0234011811a005400d80250eda006c04f8021046600440504025802e0154042809f002a00944f5807d04523272012c0150b6a0fdc04f80210132094c17e8c608043006c00fc7f30029006e00a8021003e006c0008a88803701540148025097a1b8407c801b00420bf400f8a89000a009c09184dd09c21ec447640258052006c17e80270056048c06880251e9900ae010801f1512001442a40298042007c544800500562154015801f00422a2404280290b86001409180d1010e04a4246864a8057007c0108a89010a00a42e3802700360bf425e80550246137407584e10f5a23b401982468053009c00d82fd00aa048c068802901d63272014c017004e369c02d808d0205007e04680210b6a024400f8027802e008400d8055011a021409182fd00522a240138229146e01ac5228047045e3e4c36686cb0eea1c2c4018a6b006603943ec4029802e00040648a72804f0a6404f802100360bf404685b507ee02446304021802e0084013809f010a006c02a8123045208dc0084021810a00a40528027013e091c00d80211e0602341fb823702a63c6412989e4805300a401680550886048a014c017004e027c00d848700222772013c02700360bf408d4027802e00ac03383cb006e006c17e8a3d23ce01ac40480468037009c00080b10036026c0578ddb0eae1b3406e82f904ea023407a4027815e005c05880c7005a006c04d80e90b661d3c3b587570d9a091c04f82f91e0609dc20f861c803702c4042801b014a02cc04680a3004e00bc40c402780aa048c01b8028803f0fdc63a401b810a02342ee802300d5005600a822f0006006c4a28961008e01aa00dc003002e25b401d80b112ce479c0358e0d00f62592006c0c91939000e00b801f00aa00540428003001a006c3408027007a)) (q (ReplayFast.packedGroup 3 0x41c00a800f000a001c00d80030fe6005c119800b004616c404f800d04f9002e053805515f22e44516803d0026002c17e80d10192137415d8f4c802f006c00180150fe6023402a831d0dde19ac00b803300462d844018b90802f000c2d88247013e311a007c01b003e0112003c007020e005400182fd001e005c00c808d004624f200cc09f048e11f47814017802e003c003807f01920154499400f802e000c003807f0036005417e91990dde1bac335870723b240f2003c0550036000c00a823b000e005c02180d1001d001e016878c8007006c0018017010a001c00c80c70022007401680a5004a00f40494025802e) (ReplayFast.packedGroup 1 0x500020044001801b0042011402a8b8f002a0bf473e893b00120182002c08d00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26509 : (runProg 6 (evenMask 217) (s26509,get4 s26509 0) p26509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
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
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h94 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z546 76)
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
  have good : Claims4 f s26509 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4275 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),(R Z5241 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1797,(R u61 Z6151 61),Z1797,Z1797⟩,⟨(R (R Z2821 u114 114) u120 120),Z7019,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4563,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,(R (R Z5397 u90 90) u114 114),Z1051,Z1051⟩,⟨Z1963,Z6466,Z1963,Z1963⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z365 71),(R Z4969 u29 29),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5590 u45 45),Z1210,Z1210⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6716,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3611,Z7517,Z3611,Z3611⟩⟩,⟨⟨Z599,(R (R Z5105 u29 29) u84 84),Z599,Z599⟩,⟨(R u127 Z1597 127),(R (R Z5819 u45 45) u53 53),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2461,Z6838,Z2461,Z2461⟩,⟨Z3862,(R Z7814 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4339 u45 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z5288 u45 45) u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,Z6274,Z1845,Z1845⟩,⟨(R u121 Z2952 121),(R Z7064 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z286,(R Z4651 u114 114),Z286,Z286⟩,⟨Z1088,Z5444,Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R u61 (R Z6527 u52 52) 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3430,Z7302,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),(R Z5006 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5634 u53 53),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6752,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3651,Z7607,Z3651,Z3651⟩⟩,⟨⟨Z653,(R (R Z5132 u84 84) u114 114),Z653,Z653⟩,⟨(R (R Z1656 u94 94) u128 128),(R u61 (R Z5915 u28 28) 61),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),(R Z6867 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4090 u45 45)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,(R (R (R Z5332 u29 29) u45 45) u90 90),Z882,Z882⟩,⟨Z1899,Z6350,Z1899,Z1899⟩,⟨(R u126 Z3204 126),Z7145,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4908 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1124 u94 94),(R Z5509 u29 29),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2041,(R Z6594 u52 52),Z2041,Z2041⟩,⟨Z3501,Z7340,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z479 76),Z5049,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1393 u123 123),(R Z5685 u45 45),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2345 u125 125),Z6774,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3756,(R Z7696 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5168 u45 45) u53 53) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1718,(R u61 Z6011 61),Z1718,Z1718⟩,⟨Z2642,Z6910,Z2642,Z2642⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4482 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R (R Z5359 u53 53) u90 90),Z958,Z958⟩,⟨Z1931,(R u61 Z6407 61),Z1931,Z1931⟩,⟨Z3325,Z7208,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4938 u29 29) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z5538 u29 29) u53 53),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),(R Z6666 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3534,(R Z7409 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5074 u29 29) u84 84) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1558,(R (R Z5739 u53 53) u114 114),Z1558,Z1558⟩,⟨Z2429,Z6813,Z2429,Z2429⟩,⟨Z3792,(R (R Z7761 u28 28) u52 52),Z3792,Z3792⟩⟩,⟨⟨(R u71 Z740 71),(R Z5201 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1759 u114 114),(R Z6062 u28 28),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6971,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4286 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,Z5256,Z800,Z800⟩,⟨Z1814,Z6178,Z1814,Z1814⟩,⟨Z2864,Z7042,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4584,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R (R Z5403 u90 90) u114 114),Z1058,Z1058⟩,⟨Z1971,(R u61 (R Z6495 u28 28) 61),Z1971,Z1971⟩,⟨Z3386,Z7247,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z369 71),(R Z4977 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5603,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2183 u108 108),(R Z6729 u52 52),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3616,Z7532,Z3616,Z3616⟩⟩,⟨⟨Z628,(R (R (R Z5111 u29 29) u53 53) u84 84),Z628,Z628⟩,⟨Z1614,(R (R Z5826 u45 45) u114 114),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6846 u28 28) u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3868,(R Z7833 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4377 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z5296,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,Z6298,Z1851,Z1851⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4667,Z290,Z290⟩,⟨(R (R Z1100 u30 30) u54 54),Z5462,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R Z6542 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3446,Z7321,Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z5017 u53 53),Z440,Z440⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5641 u114 114),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2259,Z6758,Z2259,Z2259⟩,⟨Z3675,(R Z7623 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5141 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5962,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z6876 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4440 u45 45),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5338 u29 29) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1905,(R Z6362 u28 28),Z1905,Z1905⟩,⟨(R u127 Z3257 127),(R Z7165 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4914 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z5516 u29 29),Z1129,Z1129⟩,⟨(R u56 Z2049 56),(R Z6614 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3509,Z7347,Z3509,Z3509⟩⟩,⟨⟨Z493,(R (R Z5059 u29 29) u84 84),Z493,Z493⟩,⟨(R u76 Z1439 76),(R Z5696 u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),Z6788,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3762,Z7713,Z3762,Z3762⟩⟩,⟨⟨(R Z704 u94 94),(R Z5176 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R Z6022 u52 52),Z1726,Z1726⟩,⟨Z2652,Z6920,Z2652,Z2652⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4515,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R Z5366 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6418,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3333,Z7219,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4944 u45 45) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z5545 u29 29) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6678,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3563,Z7469,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1580,(R (R Z5762 u45 45) u114 114),Z1580,Z1580⟩,⟨(R u107 Z2434 107),Z6818,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3826,(R Z7778 u108 108),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z748 71),Z5209,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1763 u114 114),Z6082,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2757,Z6981,Z2757,Z2757⟩,(R Z4230 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4294 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,(R Z5262 u114 114),Z804,Z804⟩,⟨Z1822,Z6198,Z1822,Z1822⟩,⟨(R u127 Z2869 127),Z7052,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z247,(R (R Z4628 u45 45) u114 114),Z247,Z247⟩,⟨Z1070,(R Z5410 u90 90),Z1070,Z1070⟩,⟨Z1975,Z6506,Z1975,Z1975⟩,⟨Z3413,(R Z7274 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z389 1),(R Z4987 u53 53),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5611 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2188 u108 108),Z6733,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3620,Z7579,Z3620,Z3620⟩⟩,⟨⟨Z635,(R (R Z5119 u45 45) u84 84),Z635,Z635⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5839 u53 53) u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2484,(R Z6852 u108 108),Z2484,Z2484⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4391 u29 29) u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,Z5305,Z873,Z873⟩,⟨Z1860,Z6318,Z1860,Z1860⟩,⟨Z3071,Z7107,Z3071,Z3071⟩⟩,⟨⟨Z294,(R Z4688 u114 114),Z294,Z294⟩,⟨Z1105,Z5471,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R (R Z6554 u28 28) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3456,(R Z7328 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z460,(R Z5034 u45 45),Z460,Z460⟩,⟨Z1368,(R Z5655 u45 45),Z1368,Z1368⟩,⟨Z2323,Z6763,Z2323,Z2323⟩,⟨Z3696,Z7662,Z3696,Z3696⟩⟩,⟨⟨Z679,(R (R Z5149 u45 45) u84 84),Z679,Z679⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6889,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4447 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z5345 u90 90),Z917,Z917⟩,⟨Z1914,Z6374,Z1914,Z1914⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7177,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4921 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5525 u29 29),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z6626,Z2058,Z2058⟩,⟨Z3519,(R Z7356 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5063 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1487,Z5715,Z1487,Z1487⟩,⟨(R u126 Z2388 126),Z6795,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3778,(R Z7742 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5188 u53 53) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z6038,Z1736,Z1736⟩,⟨(R Z2661 u123 123),Z6927,(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4531 u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z976,(R Z5375 u90 90),Z976,Z976⟩,⟨Z1953,(R u61 Z6431 61),Z1953,Z1953⟩,⟨Z3352,(R Z7223 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),(R Z4950 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5560 u29 29) u45 45) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6694 u52 52) u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3569,Z7494,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z586 76),(R Z5092 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u127 Z1586 127),(R Z5770 u53 53),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6825 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3830,(R Z7801 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z774,(R Z5224 u29 29),Z774,Z774⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨(R Z2766 u125 125),(R Z6988 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4300 u53 53) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z5273 u53 53),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1829,Z6238,Z1829,Z1829⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7060,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4642 u45 45),Z269,Z269⟩,⟨Z1076,(R (R Z5425 u29 29) u114 114),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R u61 Z6515 61),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3424,Z7294,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),Z4995,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5626 u45 45) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6743,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3644,(R Z7584 u108 108),Z3644,Z3644⟩⟩,⟨⟨Z647,(R Z5125 u84 84),Z647,Z647⟩,⟨Z1640,(R Z5855 u114 114),Z1640,Z1640⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6861 u52 52),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4406 u29 29) u53 53),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z878,(R (R Z5327 u29 29) u90 90),Z878,Z878⟩,⟨(R Z1868 u108 108),(R Z6334 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7121,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R Z4715 u53 53),Z298,Z298⟩,⟨Z1115,(R Z5488 u114 114),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R u61 (R (R Z6563 u28 28) u52 52) 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3471,Z7335,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z467 76),Z5040,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1375,(R Z5666 u114 114),Z1375,Z1375⟩,⟨Z2336,Z6768,Z2336,Z2336⟩,⟨Z3715,(R Z7689 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z687,(R Z5155 u84 84),Z687,Z687⟩,⟨(R u65 Z1703 65),Z5998,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6900,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,(R (R Z4135 u29 29) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4455 u53 53),Z88,Z88⟩,⟨Z941,(R Z5350 u90 90),Z941,Z941⟩,⟨Z1923,(R Z6394 u52 52),Z1923,Z1923⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R Z4929 u45 45),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5530 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6642,Z2071,Z2071⟩,⟨Z3528,Z7387,Z3528,Z3528⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5068 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5730 u45 45),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R Z6804 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3784,(R (R Z7750 u28 28) u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z725 7),(R Z5196 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z6050,Z1749,Z1749⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6957 u52 52),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4548,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1023,(R (R Z5390 u45 45) u90 90),Z1023,Z1023⟩,⟨Z1959,(R u61 (R Z6443 u52 52) 61),Z1959,Z1959⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R Z4960 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1195 56),(R (R (R Z5573 u29 29) u53 53) u114 114),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2128 121),(R Z6710 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3575,(R Z7512 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5100 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1591,(R Z5777 u114 114),Z1591,Z1591⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6832,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3858,(R Z7810 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R Z784 u12 12),(R Z5233 u29 29),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1792,Z6126,Z1792,Z1792⟩,⟨(R Z2771 u125 125),(R (R Z6999 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4282 u45 45) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),Z5245,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u107 Z1799 107),(R Z6154 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2825,(R (R Z7032 u52 52) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4571,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,(R Z5398 u90 90),Z1053,Z1053⟩,⟨Z1965,(R u61 Z6471 61),Z1965,Z1965⟩,⟨Z3382,Z7242,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4971 u29 29) u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R Z5594 u53 53),Z1222,Z1222⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6720,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3613,(R Z7518 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5107 u29 29) u45 45) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u127 Z1598 127),(R Z5821 u45 45),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2463,(R Z6841 u28 28),Z2463,Z2463⟩,⟨Z3863,(R Z7823 u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4346 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5290 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,(R u61 Z6275 61),Z1847,Z1847⟩,⟨(R u121 Z2953 121),Z7067,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,Z4655,Z287,Z287⟩,⟨(R Z1097 u30 30),(R Z5446 u45 45),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),Z6530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3441,Z7313,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),(R Z5008 u53 53),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5636,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2253,Z6753,Z2253,Z2253⟩,⟨Z3661,(R Z7608 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z654,(R (R Z5134 u53 53) u84 84),Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),(R u61 (R Z5947 u52 52) 61),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6869,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4091 u45 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4431,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z884,(R (R Z5333 u29 29) u90 90),Z884,Z884⟩,⟨Z1900,Z6354,Z1900,Z1900⟩,⟨(R u126 Z3205 126),(R Z7148 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4910 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1126 u94 94),(R Z5510 u29 29),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2042 56),Z6602,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3503,Z7342,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z481 76),(R Z5052 u53 53),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5687 u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2346 u125 125),(R Z6775 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3759,Z7698,Z3759,Z3759⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5170 u45 45) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1720,(R Z6014 u108 108),Z1720,Z1720⟩,⟨Z2645,Z6912,Z2645,Z2645⟩,(R (R Z4158 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4483 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z5361 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z6410 u28 28),Z1937,Z1937⟩,⟨Z3326,Z7210,Z3326,Z3326⟩⟩,⟨⟨Z334,(R Z4939 u90 90),Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5540 u29 29),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6670,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3546,Z7412,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5075 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1559,(R Z5741 u114 114),Z1559,Z1559⟩,⟨(R u127 Z2430 127),(R Z6814 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3818,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5202 u90 90) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,(R u61 (R Z6063 u28 28) 61),Z1760,Z1760⟩,⟨Z2748,(R Z6972 u28 28),Z2748,Z2748⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4288 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),Z5258,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u127 Z2865 127),Z7047,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4621 u45 45),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R (R (R Z5404 u53 53) u90 90) u114 114),Z1062,Z1062⟩,⟨Z1972,Z6498,Z1972,Z1972⟩,⟨Z3388,Z7267,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z370 71),(R Z4983 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u120 120),(R Z5604 u53 53),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2185 u108 108),Z6730,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3617,Z7547,Z3617,Z3617⟩⟩,⟨⟨Z629,(R (R Z5113 u29 29) u84 84),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5830 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6848,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3875,(R Z7843 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4379 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5298 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,Z6306,Z1854,Z1854⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7090,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z291,(R Z4674 u114 114),Z291,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5465 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6546 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3452,Z7324,Z3452,Z3452⟩⟩,⟨⟨Z446,Z5019,Z446,Z446⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5645,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6759,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3677,Z7636,Z3677,Z3677⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5142 u84 84) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u114 114),(R (R Z6879 u52 52) u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4442,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5341 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1908,Z6366,Z1908,Z1908⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7168 u52 52) u108 108),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4915 u84 84) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R Z5521 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2050 56),(R (R u61 Z6615 61) u108 108),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3512,Z7348,Z3512,Z3512⟩⟩,⟨⟨Z505,(R Z5060 u84 84),Z505,Z505⟩,⟨(R (R Z1442 u84 84) u90 90),Z5700,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z6789 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3763,(R Z7714 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5179 u53 53) u84 84) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,Z6026,Z1729,Z1729⟩,⟨Z2655,(R Z6922 u28 28),Z2655,Z2655⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4522 u45 45),Z141,Z141⟩,⟨Z969,(R (R Z5367 u90 90) u114 114),Z969,Z969⟩,⟨(R (R Z1950 u46 46) u54 54),Z6422,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3335,Z7220,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z338 7),(R Z4945 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5547 u29 29) u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z6682 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3564,(R Z7470 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5081 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1581,(R (R Z5764 u45 45) u53 53),Z1581,Z1581⟩,⟨(R u127 Z2435 127),Z6821,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3827,(R Z7787 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z749 71),Z5215,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u114 114),(R u61 Z6083 61),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2758,(R Z6982 u28 28),Z2758,Z2758⟩,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4297 u53 53) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,Z5266,Z808,Z808⟩,⟨Z1823,(R Z6218 u108 108),Z1823,Z1823⟩,⟨(R Z2874 u120 120),Z7055,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z262,(R Z4631 u45 45),Z262,Z262⟩,⟨Z1072,(R (R Z5413 u53 53) u90 90),Z1072,Z1072⟩,⟨Z1976,(R u61 Z6507 61),Z1976,Z1976⟩,⟨Z3415,(R Z7279 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z392 1),Z4989,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5613 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),Z6737,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3632,Z7580,Z3632,Z3632⟩⟩,⟨⟨Z641,(R Z5120 u84 84),Z641,Z641⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5841 u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6856,Z2489,Z2489⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4392 u29 29) u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,(R Z5314 u90 90),Z875,Z875⟩,⟨Z1863,Z6322,Z1863,Z1863⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z7113,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z295,(R Z4695 u53 53),Z295,Z295⟩,⟨Z1108,(R Z5481 u45 45),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R (R u61 (R Z6555 u28 28) 61) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3458,Z7331,Z3458,Z3458⟩⟩,⟨⟨(R Z461 u12 12),(R Z5036 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1370,Z5656,Z1370,Z1370⟩,⟨Z2325,Z6764,Z2325,Z2325⟩,⟨Z3708,(R Z7663 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z680,(R Z5150 u84 84),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6890,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4450,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5346 u90 90) u114 114),Z926,Z926⟩,⟨Z1919,Z6382,Z1919,Z1919⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7182,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4924,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5526 u29 29) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6634,Z2061,Z2061⟩,⟨Z3521,Z7364,Z3521,Z3521⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5065 u45 45) u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1490,(R Z5725 u45 45),Z1490,Z1490⟩,⟨(R u126 Z2390 126),Z6799,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3780,(R Z7743 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z716 7),(R Z5193 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R u61 Z6039 61),Z1739,Z1739⟩,⟨(R Z2663 u123 123),Z6931,(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R (R Z4175 u53 53) u84 84)⟩⟩,⟨⟨⟨Z164,Z4535,Z164,Z164⟩,⟨Z982,(R (R Z5376 u90 90) u114 114),Z982,Z982⟩,⟨Z1954,(R Z6434 u108 108),Z1954,Z1954⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4956,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R u61 (R Z6695 u52 52) 61) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3570,(R Z7497 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z589 76),(R Z5095 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u127 Z1588 127),Z5772,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u107 Z2440 107),(R Z6829 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3831,Z7803,Z3831,Z3831⟩⟩,⟨⟨Z778,(R Z5225 u29 29),Z778,Z778⟩,⟨(R Z1789 u43 43),(R u61 Z6103 61),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2767 u125 125),(R Z6993 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4307 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5275,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R u61 Z6247 61),Z1831,Z1831⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7061,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z270,(R Z4643 u45 45),Z270,Z270⟩,⟨Z1077,(R Z5435 u45 45),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z6518 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3425,Z7295,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R Z4996 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u90 90),(R (R Z5628 u45 45) u53 53),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6744 u108 108),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3645,(R Z7586 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z649,(R Z5127 u84 84),Z649,Z649⟩,⟨Z1649,(R (R Z5858 u53 53) u114 114),Z1649,Z1649⟩,⟨(R Z2504 u128 128),Z6862,(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R Z4067 u29 29)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u29 29) u53 53),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z879,(R (R Z5328 u29 29) u90 90),Z879,Z879⟩,⟨(R Z1869 u108 108),(R (R u61 Z6335 61) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u123 123) u128 128),Z7123,(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4904 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5492,Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z6566 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3472,Z7337,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z470 76),(R Z5042 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1390 u123 123),(R Z5680 u45 45),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2339,Z6771,Z2339,Z2339⟩,⟨Z3725,(R Z7690 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z689,(R (R Z5165 u45 45) u84 84),Z689,Z689⟩,⟨(R u65 Z1704 65),Z6002,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6904,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4456 u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z5353 u90 90),Z942,Z942⟩,⟨Z1924,(R u61 (R Z6395 u52 52) 61),Z1924,Z1924⟩,⟨Z3321,Z7202,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z4931 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5532 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z6646 u52 52),Z2074,Z2074⟩,⟨Z3530,Z7391,Z3530,Z3530⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z5069 u53 53) u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5732 u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2396,Z6807,Z2396,Z2396⟩,⟨Z3786,(R (R Z7752 u28 28) u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z733 71),(R Z5197 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R u61 Z6055 61),Z1751,Z1751⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6964,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4558 u45 45),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1044 u29 29),(R (R (R Z5391 u45 45) u90 90) u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1960,Z6446,Z1960,Z1960⟩,⟨Z3372,(R Z7234 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),Z4964,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1197 56),(R (R Z5575 u29 29) u114 114),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,⟨Z3579,Z7513,Z3579,Z3579⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5102 u29 29) u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u127 Z1592 127),Z5781,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6834,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3859,Z7811,Z3859,Z3859⟩⟩,⟨⟨(R u76 Z785 76),Z5237,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u107 Z1793 107),(R Z6130 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2806 126),Z7016,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4283 u45 45) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),(R Z5250 u45 45),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u107 Z1805 107),(R Z6162 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7040,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4575 u53 53),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z5399 u53 53) u90 90),Z1054,Z1054⟩,⟨Z1966,(R Z6486 u52 52),Z1966,Z1966⟩,⟨Z3384,Z7243,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4973 u29 29) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),(R Z5600 u45 45),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6724,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3614,(R Z7520 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5108 u29 29) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1600,(R (R Z5823 u45 45) u114 114),Z1600,Z1600⟩,⟨Z2472,(R Z6843 u28 28),Z2472,Z2472⟩,⟨Z3864,(R Z7825 u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4371 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5292 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z6286 u52 52),Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z7075,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R Z4659 u53 53),Z288,Z288⟩,⟨(R (R Z1098 u30 30) u54 54),Z5447,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6534 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3443,Z7314,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5638 u114 114),Z1341,Z1341⟩,⟨Z2254,Z6756,Z2254,Z2254⟩,⟨Z3668,Z7613,Z3668,Z3668⟩⟩,⟨⟨Z657,(R Z5138 u84 84),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5954,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6870 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4438 u45 45),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5334 u29 29) u90 90) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1902,Z6358,Z1902,Z1902⟩,⟨(R u126 Z3207 126),Z7153,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4911 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1127 u94 94),(R (R Z5513 u29 29) u45 45),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2044 56),Z6610,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3505,Z7345,Z3505,Z3505⟩⟩,⟨⟨Z484,(R (R Z5057 u84 84) u90 90),Z484,Z484⟩,⟨Z1427,Z5691,Z1427,Z1427⟩,⟨(R Z2347 u125 125),Z6778,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3760,Z7707,Z3760,Z3760⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5172 u84 84) u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,(R (R u61 Z6015 61) u108 108),Z1723,Z1723⟩,⟨Z2646,Z6916,Z2646,Z2646⟩,(R (R Z4159 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4486,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z5363 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 (R Z6411 u28 28) 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3327,(R Z7213 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z335 7),(R Z4941 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R Z5543 u29 29) u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),(R Z6674 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3547,(R Z7421 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5077 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1575 u29 29) u63 63),Z5745,(R (R Z1575 u29 29) u63 63),(R (R Z1575 u29 29) u63 63)⟩,⟨(R u107 Z2432 107),Z6815,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3823,Z7771,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R Z5203 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u114 114),Z6074,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2749,Z6976,Z2749,Z2749⟩,(R Z4223 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4290 u90 90) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),(R Z5260 u45 45),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1819,Z6190,Z1819,Z1819⟩,⟨(R u127 Z2866 127),Z7048,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4623 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R (R Z5406 u90 90) u114 114),Z1064,Z1064⟩,⟨Z1973,Z6502,Z1973,Z1973⟩,⟨Z3390,(R Z7268 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z386,(R Z4985 u114 114),Z386,Z386⟩,⟨(R (R Z1233 u84 84) u120 120),Z5606,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2186 u108 108),Z6731,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3618,(R Z7548 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z631,(R Z5116 u84 84),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5833 u45 45) u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6849,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3881,(R (R Z7844 u52 52) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,(R Z4383 u29 29),Z35,Z35⟩,⟨(R u65 Z856 65),(R (R Z5299 u53 53) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,(R u61 Z6307 61),Z1856,Z1856⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7096,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R Z4675 u114 114),Z292,Z292⟩,⟨(R (R Z1102 u30 30) u54 54),Z5466,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z6550 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3454,Z7326,Z3454,Z3454⟩⟩,⟨⟨Z450,(R (R Z5030 u45 45) u114 114),Z450,Z450⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5648 u53 53),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6760 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3679,(R Z7639 u108 108),Z3679,Z3679⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5144 u53 53) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6880 u108 108),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5342 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1909,Z6370,Z1909,Z1909⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7175,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4917 u53 53) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z5522 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z6618,Z2052,Z2052⟩,⟨Z3515,(R Z7349 u108 108),Z3515,Z3515⟩⟩,⟨⟨(R Z514 u12 12),(R Z5061 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1484,(R Z5711 u114 114),Z1484,Z1484⟩,⟨(R u126 Z2384 126),(R Z6791 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3764,(R Z7723 u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5181 u84 84) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R u61 Z6031 61),Z1734,Z1734⟩,⟨Z2658,Z6925,Z2658,Z2658⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨Z160,(R Z4523 u45 45),Z160,Z160⟩,⟨Z971,(R Z5371 u90 90),Z971,Z971⟩,⟨Z1951,Z6426,Z1951,Z1951⟩,⟨Z3339,Z7221,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4946 u90 90) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R Z5549 u29 29),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6686,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3566,(R Z7479 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1582,(R Z5766 u45 45),Z1582,Z1582⟩,⟨(R u127 Z2437 127),Z6822,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3828,Z7798,Z3828,Z3828⟩⟩,⟨⟨(R u71 Z751 71),(R Z5216 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,(R Z6094 u52 52),Z1765,Z1765⟩,⟨Z2761,Z6985,Z2761,Z2761⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4298 u53 53) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z5269 u45 45),Z811,Z811⟩,⟨Z1825,(R Z6226 u52 52),Z1825,Z1825⟩,⟨(R u56 Z2888 56),Z7056,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z267,(R (R Z4635 u45 45) u53 53),Z267,Z267⟩,⟨Z1073,(R Z5419 u29 29),Z1073,Z1073⟩,⟨(R u7 Z1981 7),Z6510,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3417,(R Z7283 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z398 1),Z4991,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5615,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),Z6740,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3633,Z7581,Z3633,Z3633⟩⟩,⟨⟨Z644,(R (R Z5121 u84 84) u114 114),Z644,Z644⟩,⟨Z1637,Z5845,Z1637,Z1637⟩,⟨Z2495,Z6858,Z2495,Z2495⟩,Z4055⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4399 u29 29) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z876,(R Z5320 u90 90),Z876,Z876⟩,⟨(R Z1866 u108 108),Z6330,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7117,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z296,Z4703,Z296,Z296⟩,⟨Z1112,(R (R Z5482 u45 45) u114 114),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z6558 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3469,Z7332,Z3469,Z3469⟩⟩,⟨⟨(R Z462 u12 12),Z5037,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,Z5661,Z1372,Z1372⟩,⟨Z2332,Z6766,Z2332,Z2332⟩,⟨Z3712,Z7673,Z3712,Z3712⟩⟩,⟨⟨Z683,(R (R Z5151 u84 84) u114 114),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5990 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6894,Z2613,Z2613⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z938,(R Z5347 u90 90),Z938,Z938⟩,⟨Z1920,(R Z6386 u108 108),Z1920,Z1920⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),Z4926,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5527 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R u61 Z6635 61),Z2067,Z2067⟩,⟨Z3524,(R Z7384 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z522 76),(R Z5066 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5726 u45 45) u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),Z6801,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3782,(R (R Z7746 u28 28) u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5194 u29 29) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z6042,Z1740,Z1740⟩,⟨(R Z2665 u123 123),Z6939,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4539 u53 53),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5378 u53 53) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1956,(R (R u61 Z6435 61) u108 108),Z1956,Z1956⟩,⟨Z3355,Z7230,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R Z4958 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5564 u29 29) u45 45),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6698 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3572,(R Z7499 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5096 u84 84) u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u127 Z1589 127),(R Z5774 u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2441 127),Z6830,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3832,(R Z7808 u108 108),Z3832,Z3832⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5229 u29 29) u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1790 u43 43),Z6114,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2769 u125 125),(R Z6995 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4259 u29 29) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4308 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R Z5285 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z6254 u28 28),Z1833,Z1833⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7062,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z272,(R Z4644 u45 45),Z272,Z272⟩,⟨Z1079,(R Z5437 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R (R u61 Z6519 61) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,Z7300,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),Z5000,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5630 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6745,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3647,Z7587,Z3647,Z3647⟩⟩,⟨⟨Z651,(R Z5128 u84 84),Z651,Z651⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5864 u53 53),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6864,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4414 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z880,(R (R Z5329 u29 29) u90 90),Z880,Z880⟩,⟨(R Z1893 u45 45),Z6338,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z7124 u108 108),(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4905 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5495 u53 53) u114 114),Z1121,Z1121⟩,⟨Z2030,Z6574,Z2030,Z2030⟩,⟨Z3498,Z7338,Z3498,Z3498⟩⟩,⟨⟨Z473,(R (R Z5043 u53 53) u114 114),Z473,Z473⟩,⟨(R Z1391 u123 123),(R Z5682 u45 45),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2342 u125 125),Z6772,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3729,(R Z7692 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z693,(R (R (R Z5166 u45 45) u84 84) u114 114),Z693,Z693⟩,⟨Z1706,Z6006,Z1706,Z1706⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6905,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4463,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5355 u45 45) u90 90),Z943,Z943⟩,⟨Z1925,Z6398,Z1925,Z1925⟩,⟨Z3322,Z7203,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z4933 u53 53),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R (R Z5534 u29 29) u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6650,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3531,(R Z7394 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u107 Z535 107),(R Z5071 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1499 u125 125),(R Z5734 u53 53),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6810,Z2401,Z2401⟩,⟨Z3787,(R Z7754 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z736 71),(R Z5198 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1753,Z6058,Z1753,Z1753⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6966,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,(R Z4199 u29 29)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4559 u45 45),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R (R Z5393 u45 45) u53 53) u90 90),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z1961,Z6450,Z1961,Z1961⟩,⟨Z3373,Z7237,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R Z4967 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1200 56),(R Z5579 u29 29),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2151,Z6714,Z2151,Z2151⟩,⟨Z3609,Z7514,Z3609,Z3609⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5103 u29 29) u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u127 Z1594 127),(R Z5784 u53 53),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2454,(R Z6835 u108 108),Z2454,Z2454⟩,⟨Z3860,(R Z7812 u108 108),Z3860,Z3860⟩⟩,⟨⟨Z787,(R Z5239 u45 45),Z787,Z787⟩,⟨Z1794,Z6138,Z1794,Z1794⟩,⟨(R u126 Z2807 126),Z7017,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4284 u45 45) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z798,(R Z5252 u114 114),Z798,Z798⟩,⟨(R u107 Z1808 107),Z6174,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u127 Z2862 127),Z7041,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4582,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R Z5401 u90 90),Z1056,Z1056⟩,⟨Z1969,(R Z6494 u28 28),Z1969,Z1969⟩,⟨Z3385,(R Z7244 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4975 u29 29) u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5602 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2180,Z6726,Z2180,Z2180⟩,⟨Z3615,(R (R Z7529 u28 28) u52 52),Z3615,Z3615⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R (R Z5109 u29 29) u84 84) u114 114),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1606,(R (R (R Z5824 u45 45) u53 53) u114 114),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6844 u28 28) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3866,(R (R Z7828 u52 52) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4376 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5294 u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1850,Z6294,Z1850,Z1850⟩,⟨(R u121 Z2962 121),Z7077,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,Z4666,Z289,Z289⟩,⟨(R Z1099 u54 54),Z5452,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1997 7),(R Z6538 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3445,Z7320,Z3445,Z3445⟩⟩,⟨⟨Z436,(R Z5015 u114 114),Z436,Z436⟩,⟨Z1358,(R (R Z5639 u53 53) u114 114),Z1358,Z1358⟩,⟨Z2256,Z6757,Z2256,Z2256⟩,⟨Z3672,(R Z7614 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z663,(R (R Z5140 u45 45) u84 84),Z663,Z663⟩,⟨(R u1 Z1666 1),Z5958,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z6874 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4107 u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4439 u45 45),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5336 u29 29) u53 53) u90 90),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1903,(R u61 Z6359 61),Z1903,Z1903⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7155,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4913 u45 45) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1128 u94 94),(R (R Z5515 u29 29) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2047 56),(R u61 Z6611 61),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3506,Z7346,Z3506,Z3506⟩⟩,⟨⟨(R Z491 u90 90),(R Z5058 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),(R (R Z5694 u53 53) u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2377 126),Z6786,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3761,(R Z7708 u108 108),Z3761,Z3761⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5174 u53 53) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,Z6018,Z1724,Z1724⟩,⟨Z2649,Z6919,Z2649,Z2649⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4490 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5365 u45 45) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6414,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3328,Z7216,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),(R Z4942 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R Z5544 u29 29),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),(R (R u61 Z6675 61) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3550,(R (R Z7451 u28 28) u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5078 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5748 u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6816 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3825,Z7777,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u114 114),(R u61 Z6079 61),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2755,Z6977,Z2755,Z2755⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4291 u90 90) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z5261,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1820,(R u61 Z6191 61),Z1820,Z1820⟩,⟨(R u127 Z2868 127),(R Z7049 u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4627 u45 45) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R (R Z5408 u53 53) u90 90),Z1067,Z1067⟩,⟨Z1974,(R u61 Z6503 61),Z1974,Z1974⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩,⟨⟨Z387,Z4986,Z387,Z387⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5609 u45 45),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2187,Z6732,Z2187,Z2187⟩,⟨Z3619,(R Z7557 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z632,(R Z5117 u84 84),Z632,Z632⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5838 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2482,Z6851,Z2482,Z2482⟩,⟨Z3915,(R Z7845 u108 108),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4384 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R Z5301 u114 114),Z864,Z864⟩,⟨Z1857,(R Z6310 u28 28),Z1857,Z1857⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7102,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4679 u53 53) u114 114),Z293,Z293⟩,⟨Z1103,(R Z5467 u114 114),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R u61 (R Z6551 u28 28) 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3455,Z7327,Z3455,Z3455⟩⟩,⟨⟨Z459,(R (R Z5032 u45 45) u53 53),Z459,Z459⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5653,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6762 u52 52),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3691,(R (R Z7650 u28 28) u52 52),Z3691,Z3691⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5146 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6885,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4446 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5344 u45 45) u90 90),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1911,(R u61 Z6371 61),Z1911,Z1911⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7176,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4919 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z5524 u29 29) u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,(R Z6622 u52 52),Z2057,Z2057⟩,⟨Z3517,Z7352,Z3517,Z3517⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5062 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1485,(R Z5713 u53 53),Z1485,Z1485⟩,⟨(R u126 Z2386 126),Z6793,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3776,(R Z7729 u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z713 7),(R Z5185 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R u61 Z6035 61),Z1735,Z1735⟩,⟨(R Z2660 u123 123),Z6926,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4524 u45 45),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z973,(R (R Z5374 u45 45) u90 90),Z973,Z973⟩,⟨Z1952,Z6430,Z1952,Z1952⟩,⟨Z3351,Z7222,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4948 u53 53) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z5559 u29 29) u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z6690 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3568,Z7490,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5086 u84 84) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u127 Z1583 127),(R Z5768 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u107 Z2438 107),Z6824,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3829,(R Z7799 u108 108),Z3829,Z3829⟩⟩,⟨⟨Z758,(R Z5223 u29 29),Z758,Z758⟩,⟨(R Z1787 u43 43),Z6098,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2764,Z6987,Z2764,Z2764⟩,(R Z4239 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4299 u53 53) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z5271 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6234,Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7057,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4636 u45 45) u53 53),Z268,Z268⟩,⟨Z1075,(R Z5424 u29 29),Z1075,Z1075⟩,⟨(R u7 Z1984 7),Z6514,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3422,(R (R Z7288 u52 52) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),Z4992,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5625 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2233 107),Z6741,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3642,Z7583,Z3642,Z3642⟩⟩,⟨⟨Z646,(R (R Z5123 u53 53) u84 84),Z646,Z646⟩,⟨Z1638,(R Z5848 u53 53),Z1638,Z1638⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6859 u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4403 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z877,(R (R Z5321 u90 90) u114 114),Z877,Z877⟩,⟨Z1867,(R u61 Z6331 61),Z1867,Z1867⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7120,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z297,Z4704,Z297,Z297⟩,⟨Z1114,(R Z5486 u45 45),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z6562 u28 28) u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3470,(R Z7333 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z466 u12 12),(R Z5038 u53 53),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1373,Z5665,Z1373,Z1373⟩,⟨Z2334,Z6767,Z2334,Z2334⟩,⟨Z3713,(R Z7678 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z685,(R (R Z5153 u53 53) u84 84),Z685,Z685⟩,⟨(R u65 Z1701 65),Z5994,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩,(R (R Z4134 u29 29) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4453 u53 53),Z87,Z87⟩,⟨Z940,(R (R Z5348 u53 53) u90 90),Z940,Z940⟩,⟨Z1921,(R (R u61 Z6387 61) u108 108),Z1921,Z1921⟩,⟨Z3318,Z7187,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),Z4927,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z5528 u29 29) u53 53),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,(R Z6638 u108 108),Z2069,Z2069⟩,⟨Z3525,Z7385,Z3525,Z3525⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5067 u84 84) u114 114),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5728 u45 45) u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z6802 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3783,(R Z7749 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z723 7),(R Z5195 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z6046,Z1743,Z1743⟩,⟨Z2700,Z6941,Z2700,Z2700⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4547,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5380 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1957,(R Z6442 u52 52),Z1957,Z1957⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),Z4959,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5566 u29 29) u114 114),Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z6702 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3574,Z7505,Z3574,Z3574⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5097 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1590,(R (R Z5775 u53 53) u114 114),Z1590,Z1590⟩,⟨(R u127 Z2443 127),Z6831,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3854,Z7809,Z3854,Z3854⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5231 u29 29) u53 53),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1791 u43 43),Z6118,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2770 u125 125),(R Z6996 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z5286 u45 45) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R u61 Z6271 61),Z1836,Z1836⟩,⟨(R u121 Z2951 121),Z7063,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z285,(R Z4650 u114 114),Z285,Z285⟩,⟨Z1082,Z5441,Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z6526 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3428,Z7301,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5632 u114 114),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6748,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3649,(R (R Z7595 u28 28) u52 52),Z3649,Z3649⟩⟩,⟨⟨Z652,(R (R Z5130 u45 45) u84 84),Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),(R u61 Z5907 61),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6865 u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4415 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z881,(R (R Z5330 u29 29) u90 90),Z881,Z881⟩,⟨(R (R Z1895 u45 45) u53 53),(R Z6342 u52 52),(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7127,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4907 u29 29) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1123 u94 94),(R Z5497 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u56 Z2038 56),(R Z6586 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3500,(R Z7339 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z477 76),(R Z5045 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1392 u123 123),(R (R Z5683 u45 45) u53 53),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2344 u125 125),Z6773,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3732,(R (R Z7695 u28 28) u52 52),Z3732,Z3732⟩⟩,⟨⟨Z696,(R (R Z5167 u45 45) u84 84),Z696,Z696⟩,⟨Z1712,Z6010,Z1712,Z1712⟩,⟨(R (R Z2638 u52 52) u59 59),Z6906,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4481 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R Z5356 u90 90),Z954,Z954⟩,⟨Z1928,Z6406,Z1928,Z1928⟩,⟨Z3323,Z7204,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),Z4935,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5536 u29 29) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6654,Z2078,Z2078⟩,⟨Z3533,Z7400,Z3533,Z3533⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5073 u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R u107 Z2428 107),Z6811,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3789,(R (R Z7759 u28 28) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5200 u45 45) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R u61 Z6059 61),Z1756,Z1756⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6969 u52 52),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z4203⟩⟩,⟨⟨⟨Z194,Z4562,Z194,Z194⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5395 u45 45) u90 90),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1962,Z6462,Z1962,Z1962⟩,⟨Z3375,Z7240,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z364 71),(R Z4968 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1203,(R (R Z5582 u29 29) u53 53),Z1203,Z1203⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6715,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3610,Z7515,Z3610,Z3610⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z5104 u29 29) u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u127 Z1595 127),(R (R Z5817 u45 45) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2459,(R Z6837 u52 52),Z2459,Z2459⟩,⟨Z3861,(R (R Z7813 u52 52) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u76 Z791 76),Z5240,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u107 Z1796 107),Z6150,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2818 126),(R Z7018 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4274 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26509 ok26509)
